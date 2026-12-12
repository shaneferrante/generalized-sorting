import GeneralizedSorting.RamCompiledRun

namespace GeneralizedSorting.RAM

/-- Conservative accounting in word positions: each instruction may operate
on a whole w-bit word. Random-access memory remains the RAM-001 model. -/
def weightedInstructionBudget (w instructions : ℕ) : ℕ := instructions * (w + 1)

theorem compiled_metadata_fits {R : ℕ} (code : Machine.Code R) (h : Machine.HeapState R) (cost : ℕ) :
    let w := wordWidth (compilationBound code h cost)
    (compiledWordProgram code w).length < 2 ^ w ∧ R + 1 < 2 ^ w := by
  have hb := wordWidth_fits (compilationBound code h cost)
  constructor
  · simp only [compiledWordProgram, List.length_map, closedProgram_length]
    exact (show codeSize code + 1 ≤ compilationBound code h cost by dsimp [compilationBound]; omega).trans_lt hb
  · exact (show R + 1 ≤ compilationBound code h cost by dsimp [compilationBound]; omega).trans_lt hb

theorem weightedInstructionBudget_bound (B cost : ℕ) :
    weightedInstructionBudget (wordWidth B) (4 * cost) ≤ 4 * cost * (B + 2) := by
  have hh := Nat.log2_le_self B
  unfold weightedInstructionBudget wordWidth
  exact Nat.mul_le_mul_left _ (by omega)

/-- Two finite address banks, R+1 registers, and one program counter. -/
def storageBits (R w : ℕ) : ℕ := (2 * 2 ^ w + R + 2) * w

theorem storageBits_bound (R B : ℕ) :
    storageBits R (wordWidth B) ≤ (4 * (B + 1) + R + 2) * (B + 1) := by
  have hc := wordWidth_capacity B
  have hw : wordWidth B ≤ B + 1 := Nat.succ_le_succ (Nat.log2_le_self B)
  exact Nat.mul_le_mul (by omega) hw

end GeneralizedSorting.RAM
