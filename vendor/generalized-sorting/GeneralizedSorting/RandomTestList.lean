import GeneralizedSorting.MachineTestSetup
import GeneralizedSorting.RandomSampleBlock

namespace GeneralizedSorting.RandomRAM

set_option maxRecDepth 8192

/-- A complete list sampler. Public inputs: m19,R20,confidence21,fallback22.
It computes its finite bit budget, generates the bits, and allocates the list. -/
def testListBlock : Block 26 := .seq (.pure Machine.testParametersCode)
  (.seq (.pure (.op (.copy 0 25))) (.seq generateTapeBlock (.pure Machine.testListSetupCode)))

def testListBudget (m R confidence : ℕ) : ℕ := Machine.testParametersBudget m R confidence +
  6 * Machine.testSampleBits m R confidence +
  Machine.testDrawListBudget m R (Machine.testSampleCount R confidence) + 15

theorem testListBlock_exec (m R confidence : ℕ) (fallback : Fin m) (s : Machine.Store 26)
    (h19 : s 19 = Machine.Data.unary m) (h20 : s 20 = Machine.Data.unary R)
    (h21 : s 21 = Machine.Data.unary confidence) (h22 : s 22 = Machine.Data.unary fallback.val)
    (tape : ℕ → Fin 2) (offset : ℕ) :
    let B := Machine.testSampleBits m R confidence
    let samples := ((drawListProgram (testDrawProgram m R fallback)
      (Machine.testSampleCount R confidence)).run (reversedPrefix tape offset B) 0).1
    ∃ out cost, BlockExec tape testListBlock s offset out (offset + B) cost ∧
      cost ≤ testListBudget m R confidence ∧
      out 16 = Machine.Data.list (samples.map (fun i => Machine.Data.unary i.val)) := by
  obtain ⟨a, ca, ha, hca, ha23, ha15, ha25⟩ := Machine.testParametersCode_exec m R confidence s h19 h20 h21
  let b := (Machine.Op.copy (0 : Fin 26) 25).apply a
  have hb0 : b 0 = Machine.Data.unary (Machine.testSampleBits m R confidence) := by
    simpa [b, Machine.Op.apply] using ha25
  obtain ⟨c, hg, hc24⟩ := generateTapeBlock_exec _ b hb0 tape offset
  have hc19 : c 19 = Machine.Data.unary m := by
    simpa [b, Machine.Op.apply] using (hg.frame 19 (by decide)).trans ((ha.frame 19 (by decide)).trans h19)
  have hc22 : c 22 = Machine.Data.unary fallback.val := by
    simpa [b, Machine.Op.apply] using (hg.frame 22 (by decide)).trans ((ha.frame 22 (by decide)).trans h22)
  have hc23 : c 23 = Machine.Data.unary (Machine.testSampleCount R confidence) := by
    simpa [b, Machine.Op.apply] using (hg.frame 23 (by decide)).trans ha23
  have hc15 : c 15 = Machine.Data.unary (Nat.clog 2 R) := by
    simpa [b, Machine.Op.apply] using (hg.frame 15 (by decide)).trans ha15
  obtain ⟨out, cd, hd, hcd, ho16, _⟩ := Machine.testListSetupCode_exec m R fallback
    (Machine.testSampleCount R confidence) (reversedPrefix tape offset (Machine.testSampleBits m R confidence))
    (Machine.testSampleBits m R confidence) (by rfl) c hc19
    (hc24.trans (generatedTape_data _ _ _)) hc22 hc23 hc15
  refine ⟨out, ca + cd + 6 * Machine.testSampleBits m R confidence + 7, ?_, ?_, ho16⟩
  · have hh := BlockExec.seq (BlockExec.pure ha offset)
      (BlockExec.seq (BlockExec.pure (Machine.Exec.op (.copy 0 25) a) offset)
        (BlockExec.seq hg (BlockExec.pure hd _)))
    convert hh using 1
    omega
  · dsimp only [testListBudget]
    omega

def testListPolynomial (m R confidence : ℕ) : ℕ := Machine.testParametersBudget m R confidence +
  6 * (R ^ 2 * confidence * m) +
  R * confidence * (R * (30 * m ^ 2 + 56 * m + 59) + 19) + 24

theorem testListBudget_polynomial (m R confidence : ℕ) :
    testListBudget m R confidence ≤ testListPolynomial m R confidence := by
  have hb := Nat.mul_le_mul_left 6 (Machine.testSampleBits_bound m R confidence)
  have hd := Nat.mul_le_mul (Machine.testSampleCount_bound R confidence)
    (Nat.add_le_add_right (Nat.mul_le_mul_right (30 * m ^ 2 + 56 * m + 59) (rejectionBits_le R)) 19)
  dsimp only [testListBudget, testListPolynomial, Machine.testDrawListBudget, Machine.testDrawCost]
  simp only [rejectionBits, Nat.add_assoc, Nat.reduceAdd] at hd ⊢
  omega

end GeneralizedSorting.RandomRAM
