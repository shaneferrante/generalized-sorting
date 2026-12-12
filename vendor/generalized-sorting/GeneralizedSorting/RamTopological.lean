import GeneralizedSorting.MachineTopologicalHeap
import GeneralizedSorting.RamCompiledRun

namespace GeneralizedSorting.RAM
open Machine

def topoRamWidth {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N)) (fuel : ℕ) : ℕ :=
  wordWidth (compilationBound topoCode (topoHeapInitial Q S fuel) (topoSourceBudget N fuel))

def topoRamResult {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N)) (fuel : ℕ) :
    WordConfig 18 (topoRamWidth Q S fuel) :=
  wordRun (compiledWordProgram topoCode (topoRamWidth Q S fuel))
    (4 * topoSourceBudget N fuel) (compiledWordInitial (topoRamWidth Q S fuel) (topoHeapInitial Q S fuel))

/-- All-input bounded-word execution; the word width uses only a public upper
budget and the input heap. Cycles and insufficient fuel still terminate. -/
theorem topoRam_correct {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N)) (fuel : ℕ) :
    (topoRamResult Q S fuel).pc.val = codeSize topoCode ∧
      ∃ out : HeapState 17, WordRep (encodeHeap out) (topoRamResult Q S fuel).state ∧
        Represents out.heap (((topoRamResult Q S fuel).state.regs (15 : Fin 18)).val)
          (Data.list ((topoListFuel Q fuel S).map (fun v => Data.unary v.val))) := by
  obtain ⟨out, c, he, hc, ho⟩ := topoInitial_exec Q S fuel
  obtain ⟨hp, hout, hw, hr⟩ := compile_budget_word_run he (topoHeapInitial Q S fuel)
    (topoHeapInitial_rep Q S fuel) (topoHeapInitial_bounded Q S fuel) (topoSourceBudget N fuel) hc
  have hreg := hw.1 (15 : Fin 17).castSucc
  change (((topoRamResult Q S fuel).state.regs (15 : Fin 18)).val) = hout.regs 15 at hreg
  refine ⟨hp, hout, hw, ?_⟩
  rw [hreg, ← ho]
  exact hr 15

theorem topoRam_instruction_bound (N fuel : ℕ) :
    4 * topoSourceBudget N fuel = fuel * (48 * N * N + 152 * N + 184) + 28 := by
  simp only [topoSourceBudget]
  ring

theorem topoRam_compilation_bound {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N)) (fuel : ℕ) :
    compilationBound topoCode (topoHeapInitial Q S fuel) (topoSourceBudget N fuel) ≤
      2 * N * N + 3 * N + fuel + 4 * topoSourceBudget N fuel + codeSize topoCode + 19 := by
  have hh := topoHeapInitial_size Q S fuel
  simp only [compilationBound]
  omega

theorem topoRam_capacity_bound {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N)) (fuel : ℕ) :
    2 ^ topoRamWidth Q S fuel ≤
      2 * (2 * N * N + 3 * N + fuel + 4 * topoSourceBudget N fuel + codeSize topoCode + 20) := by
  have hc := wordWidth_capacity (compilationBound topoCode (topoHeapInitial Q S fuel) (topoSourceBudget N fuel))
  have hb := topoRam_compilation_bound Q S fuel
  dsimp [topoRamWidth]
  omega

end GeneralizedSorting.RAM
