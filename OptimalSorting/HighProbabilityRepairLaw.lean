import OptimalSorting.HighProbabilityRepairAttemptMachine
import OptimalSorting.HighProbabilityWordLaw

namespace OptimalSorting.HighProbability.RepairAttemptMachine
open Model GeneralizedSorting Machine QueryRAM Polynomial SorterMachine
open FillMachine (readDirection)
variable {n : ℕ} {G : Graph n}

/-- An adaptive caller can observe both the flag and the total physical count.
On either outcome it resumes on fresh bits, even when the guarded machine and
the limited repair specification consume different numbers of bits on failure. -/
theorem repair_continuation_law (H : Polynomial ℕ) : ∃ F : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n}
    (S : Finset (Arc n)) (h : Hidden G) (s : Store 106) (heap : HeapState 106) (q : ℕ),
    let a := predictionErrorFactor*n*Phases.L n
    SorterMachine.Inputs G s → s 78=EdgeMatrixMachine.matrix S → s 103=Data.unary a →
    StoreRep heap s → heap.heap.Bounded → heap.heap.length≤H.eval n →
    let machine := WordLaw.block (Repair.graph G) code 0 1 13 heap (F.eval n) q
    let ideal := WordLaw.counted (repairAttempt (readDirection (G:=G) S) 3 a) q
    let oracle := fun e => e.answer (Repair.hidden h)
    ∀ {α : Type} (next : Data × ℕ → QueryProgram (Repair.graph G) α),
      (machine.bind (fun x => next (x.1.state.readData 1 (x.1.state.regs 2),x.2))).law oracle =
      (ideal.bind (fun x => next (Data.bit x.1.isSome,x.2))).law oracle := by
  obtain ⟨F,_,words⟩ := repair_words H
  refine ⟨F,?_⟩
  intro n G S h s heap q a hs h78 h103 rep bounded hh machine ideal oracle α next
  apply WordLaw.continue_law machine ideal oracle
    (fun x => (x.1.state.readData 1 (x.1.state.regs 2),x.2)) (fun x => (Data.bit x.1.isSome,x.2)) next
  intro tape
  let bits := fun i => decide (tape i=1)
  have same : SamplerWork.coinTape bits=tape := by
    funext i
    rcases (show tape i=0 ∨ tape i=1 by have := (tape i).isLt; omega) with z|z <;>
      simp [bits,SamplerWork.coinTape,z]
  have path := WordLaw.block_run (G:=Repair.graph G) code 0 1 13 heap (F.eval n) q oracle tape 0
  have model := WordLaw.counted_run (repairAttempt (readDirection (G:=G) S) 3 a) oracle tape 0 q
  have checked := words S h bits 0 q s heap hs h78 h103 rep bounded hh
  simp only [RepairTape.observe,same] at checked
  dsimp only [machine,ideal]
  rw [path.1,model.1]
  exact Prod.ext checked.2.2.1 checked.2.1

end OptimalSorting.HighProbability.RepairAttemptMachine
