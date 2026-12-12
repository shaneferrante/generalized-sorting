import OptimalSorting.RepairTape
import OptimalSorting.RepairStateMachine

namespace OptimalSorting.RepairTape
open Model FairCompiler GeneralizedSorting CallTrace
variable {n : ℕ} {G : Graph n} {α β : Type}

theorem observe_bind (h : Hidden G) (bits : ℕ → Bool) (p : QueryProgram (Repair.graph G) α) (f : α → QueryProgram (Repair.graph G) β) (i : ℕ) :
    let a := observe h bits p i
    let b := observe h bits (f a.value) a.nextBit
    observe h bits (p.bind f) i=⟨b.value,b.nextBit,a.queries+b.queries⟩ := by
  induction p generalizing i with
  | ret v => simp [observe,QueryProgram.run,QueryProgram.bind]
  | flip k ih => exact ih _ _
  | ask e k ih =>
    simp only [QueryProgram.bind,observe,QueryProgram.run]
    have law := ih (e.answer (Repair.hidden h)) i
    dsimp only [observe] at law; rw [law]; dsimp only; congr 1; omega

theorem observe_map (h : Hidden G) (bits : ℕ → Bool) (p : QueryProgram (Repair.graph G) α) (f : α → β) (i : ℕ) :
    let a := observe h bits p i
    observe h bits (p.map f) i=⟨f a.value,a.nextBit,a.queries⟩ := by simp [QueryProgram.map,observe_bind,observe,QueryProgram.run]

theorem observe_fromBits (h : Hidden G) (bits : ℕ → Bool) (p : BitProgram α) (i : ℕ) :
    let a := p.run (SamplerWork.coinTape bits) i
    observe h bits (QueryProgram.fromBits _ p) i=⟨a.1,a.2,0⟩ := by
  induction p generalizing i with
  | ret => rfl
  | flip k ih => exact ih _ _

theorem observe_support (h : Hidden G) (bits : ℕ → Bool) (p : QueryProgram (Repair.graph G) α) (i : ℕ) :
    (observe h bits p i).value∈(p.law (fun e => e.answer (Repair.hidden h))).support := by
  induction p generalizing i with
  | ret => simp [observe,QueryProgram.run,QueryProgram.law]
  | ask e k ih => exact ih _ _
  | flip k ih =>
    apply (PMF.mem_support_bind_iff ..).mpr
    exact ⟨_,by simp,ih (SamplerWork.coinTape bits i) (i+1)⟩

theorem available_bits (h : Hidden G) (bits : ℕ → Bool) (p : QueryProgram (Repair.graph G) α) (i : ℕ) :
    (observe h bits p i).nextBit ≤ i+p.bitCount := (p.run_resource_bounds _ _ _).2.1

theorem complete_knowledge (h : Hidden G) (pred : Edge G → Bool) (s : RepairState n)
    (hi : RepairInvariant (Repair.prediction pred) (Repair.hidden h) s) (full : s.processed=Finset.univ) :
    topSort s.known Finset.univ n=h.order := by
  have arc (a : Arc n) (ha : a∈s.known) : h.rank a.1<h.rank a.2 := (Repair.before_iff h _ _).mp (hi.truthful a ha)
  have hc := repairInvariant_induced (Repair.prediction pred) (Repair.hidden h) s hi (Repair.prediction_covers pred)
  rw [full] at hc
  have path : h.order.IsChain (fun u v => (u,v)∈s.known) := by
    apply List.isChain_iff_getElem.mpr
    intro j hj
    exact hc _ (Finset.mem_univ _) _ (Finset.mem_univ _) (h.path.getElem j hj)
      ((Repair.before_iff h _ _).mpr (h.increasing.isChain.getElem j hj))
  simpa [h.complete,Repair.order_length] using topSort_correct s.known h.rank arc h.order h.increasing path

end OptimalSorting.RepairTape
