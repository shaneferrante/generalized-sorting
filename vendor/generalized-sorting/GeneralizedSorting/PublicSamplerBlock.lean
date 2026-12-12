import GeneralizedSorting.MachineSamplerSetup
import GeneralizedSorting.ComputedSampleBlock

namespace GeneralizedSorting.RandomRAM

/-- Public Q19, precision21 and N22 are the only input values. The small-N
branch returns the initialized rank without drawing a coin. -/
def publicSamplerBlock : Block 26 := .seq (.pure Machine.samplerSetupCode)
  (.seq (.pure Machine.samplerGuardCode) (.branch 0 (.pure (.op (.copy 9 20))) computedSampleBlock))

def publicSamplerBudget (N p : ℕ) : ℕ := Machine.samplerSetupBudget N p + 7 +
  computedSampleBudget N (samplerRetries N p) (mixingSteps N p)

def publicSamplerBits (N p : ℕ) : ℕ := if 2 ≤ N then 4 * p ^ 3 * N ^ 13 else 0

theorem sampleBitBudget_public (N p : ℕ) :
    Machine.sampleBitBudget N (samplerRetries N p) (mixingSteps N p) = 4 * p ^ 3 * N ^ 13 := by
  unfold Machine.sampleBitBudget samplerRetries mixingSteps
  ring

set_option maxRecDepth 4000 in
theorem publicSamplerBlock_exec {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (hn : 2 ≤ N) (p : ℕ) (s : Machine.Store 26)
    (h19 : s 19 = Machine.columnsData (Machine.directedColumns Q))
    (h21 : s 21 = Machine.Data.unary p) (h22 : s 22 = Machine.Data.unary N)
    (tape : ℕ → Fin 2) (offset : ℕ) :
    let B := publicSamplerBits N p
    ∃ out c, BlockExec tape publicSamplerBlock s offset out (offset + B) c ∧
      c ≤ publicSamplerBudget N p ∧
      out 9 = Machine.Data.list (Machine.rankValues
        ((extensionSamplerProgram Q hn p).run (reversedPrefix tape offset B) 0).1.val) := by
  obtain ⟨a, ca, ha, hca, ha20, ha25, ha23⟩ := Machine.samplerSetupCode_exec Q inferInstance p s h19 h21 h22
  obtain ⟨b, hb, hb0⟩ := Machine.samplerGuardCode_exec N a ((ha.frame 22 (by decide)).trans h22)
  obtain ⟨out, c, he, hc, ho9, _⟩ := computedSampleBlock_exec Q (initialExtension Q inferInstance) hn
    (samplerRetries N p) (mixingSteps N p) b
    ((hb.frame 19 (by decide)).trans ((ha.frame 19 (by decide)).trans h19))
    ((hb.frame 20 (by decide)).trans ha20)
    ((hb.frame 22 (by decide)).trans ((ha.frame 22 (by decide)).trans h22))
    ((hb.frame 23 (by decide)).trans ha23) ((hb.frame 25 (by decide)).trans ha25) tape offset
  have hbpair : b 0 = .pair .nil (Machine.Data.unary (N - 2)) := by
    rw [hb0, show N - 1 = (N - 2) + 1 by omega, Machine.Data.unary]
  have hB : Machine.sampleBitBudget N (samplerRetries N p) (mixingSteps N p) = publicSamplerBits N p := by
    simp [publicSamplerBits, hn, sampleBitBudget_public]
  refine ⟨out, ca + c + 6, ?_, ?_, ?_⟩
  · have hh := BlockExec.seq (BlockExec.pure (tape := tape) ha offset)
      (BlockExec.seq (BlockExec.pure hb offset) (BlockExec.branch_pair (a := .pure (.op (.copy 9 20))) hbpair he))
    convert hh using 1 <;> omega
  · dsimp [publicSamplerBudget]
    omega
  · simpa only [hB, extensionSamplerProgram] using ho9

set_option maxRecDepth 4000 in
theorem publicSamplerBlock_small {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (hn : N ≤ 1) (p : ℕ) (s : Machine.Store 26)
    (h19 : s 19 = Machine.columnsData (Machine.directedColumns Q))
    (h21 : s 21 = Machine.Data.unary p) (h22 : s 22 = Machine.Data.unary N)
    (tape : ℕ → Fin 2) (offset : ℕ) :
    ∃ out c, BlockExec tape publicSamplerBlock s offset out offset c ∧
      c ≤ publicSamplerBudget N p ∧
      out 9 = Machine.Data.list (Machine.rankValues (initialExtension Q inferInstance).val) := by
  obtain ⟨a, ca, ha, hca, ha20, _, _⟩ := Machine.samplerSetupCode_exec Q inferInstance p s h19 h21 h22
  obtain ⟨b, hb, hb0⟩ := Machine.samplerGuardCode_exec N a ((ha.frame 22 (by decide)).trans h22)
  have hz : b 0 = .nil := by simpa [show N - 1 = 0 by omega, Machine.Data.unary] using hb0
  let out := (Machine.Op.copy (9 : Fin 26) 20).apply b
  refine ⟨out, ca + 7, ?_, ?_, ?_⟩
  · have hh := BlockExec.seq (BlockExec.pure (tape := tape) ha offset) (BlockExec.seq (BlockExec.pure hb offset)
      (BlockExec.branch_nil (b := computedSampleBlock) hz (BlockExec.pure (Machine.Exec.op (.copy 9 20) b) offset)))
    convert hh using 1
    omega
  · dsimp [publicSamplerBudget]
    omega
  · simpa [out, Machine.Op.apply] using (hb.frame 20 (by decide)).trans ha20

end GeneralizedSorting.RandomRAM
