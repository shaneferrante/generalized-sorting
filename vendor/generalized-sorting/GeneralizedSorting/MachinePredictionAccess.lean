import GeneralizedSorting.MachineGraphAccess
import GeneralizedSorting.PredictionEncoding
import GeneralizedSorting.RamCompiledRun
import GeneralizedSorting.RamReadData
import GeneralizedSorting.RamWordCost
import GeneralizedSorting.RamArrayRun
import GeneralizedSorting.MachinePacking

namespace GeneralizedSorting.Machine

/-- The existing computed matrix-access code also reads directed predictions;
no symmetry assumption on the table is used. -/
theorem predictionAccessCode_exec {N : ℕ} (prediction : PairPrediction N) (u v : Fin N) (s : Store 8)
    (h0 : s 0 = Data.unary u.val) (h1 : s 1 = Data.unary N) (h2 : s 2 = Data.unary v.val)
    (h6 : s 6 = RandomRAM.predictionData prediction) :
    ∃ out, Exec graphAccessCode s out (graphAccessCost N u.val v.val) ∧
      out 7 = Data.bit (prediction u v) := by
  obtain ⟨small, hs, hs2, _, _⟩ := multiplyAddCode_exec u.val N v.val
    (s ∘ graphArithmeticRegisters) h0 h1 h2
  obtain ⟨mid, hm, hp⟩ := hs.rename graphArithmeticRegisters graphArithmeticRegisters_injective s rfl
  have hm2 : mid 2 = Data.unary (graphIndex u v).val := by
    simpa only [graphIndex_value] using (congrFun hp 2).trans hs2
  have hm6 : mid 6 = RandomRAM.predictionData prediction := (hm.frame 6 (by decide)).trans h6
  rw [RandomRAM.predictionData_flat] at hm6
  obtain ⟨smallOut, ho, ho2, _, _⟩ := lookupCode_exec (graphIndex u v).val
    (List.ofFn (fun i : Fin (N * N) => Data.bit (prediction (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)))
    (mid ∘ graphLookupRegisters) hm2 hm6
  obtain ⟨out, hout, hpout⟩ := ho.rename graphLookupRegisters graphLookupRegisters_injective mid rfl
  refine ⟨out, ?_, (congrFun hpout 2).trans (ho2.trans (RandomRAM.predictionData_lookup prediction u v))⟩
  have hh := Exec.seq hm hout
  convert hh using 1
  simp only [graphAccessCost, graphIndex_value]
  ring

end GeneralizedSorting.Machine

namespace GeneralizedSorting.RAM
open Machine

def predictionAccessResult {N : ℕ} (u v : Fin N) (h : HeapState 8) :=
  let w := wordWidth (compilationBound graphAccessCode h (graphAccessCost N u.val v.val))
  wordRun (compiledWordProgram graphAccessCode w) (4 * graphAccessCost N u.val v.val)
    (compiledWordInitial w h)

theorem predictionAccess_correct {N : ℕ} (prediction : PairPrediction N) (u v : Fin N)
    (s : Store 8) (h0 : s 0 = Data.unary u.val) (h1 : s 1 = Data.unary N)
    (h2 : s 2 = Data.unary v.val) (h6 : s 6 = RandomRAM.predictionData prediction)
    (h : HeapState 8) (hr : StoreRep h s) (hH : h.heap.Bounded) :
    let result := predictionAccessResult u v h
    result.pc.val = codeSize graphAccessCode ∧
      result.state.readData 1 (result.state.regs 7) = Data.bit (prediction u v) := by
  obtain ⟨out, he, ho⟩ := predictionAccessCode_exec prediction u v s h0 h1 h2 h6
  obtain ⟨hp, hout, hw, hro⟩ := compile_budget_word_run he h hr hH (graphAccessCost N u.val v.val) (le_refl _)
  refine ⟨hp, ?_⟩
  have hb : (out 7).nodes ≤ 1 := by rw [ho]; cases prediction u v <;> decide
  dsimp only [predictionAccessResult]
  rw [WordRep.readData _ _ hw, hw.1]
  exact (storeRep_readData hout out hro 7 1 hb).trans ho

theorem predictionAccess_instruction_bound {N : ℕ} (u v : Fin N) :
    4 * graphAccessCost N u.val v.val ≤ 32 * N ^ 2 + 48 * N + 28 := by
  have hh := graphAccessCost_bound u v
  omega

end GeneralizedSorting.RAM


