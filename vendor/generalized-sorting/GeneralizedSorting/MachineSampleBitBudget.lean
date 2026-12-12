import GeneralizedSorting.MachineProduct26
import GeneralizedSorting.RamSampleWalk

namespace GeneralizedSorting.Machine

def sampleBitBudget (N trials steps : ℕ) : ℕ := 2 * (N ^ 3 * trials * steps)

theorem sampleBitBudget_sufficient (N trials steps : ℕ) :
    steps * (trials * rejectionBits (extensionLabelCount N)) ≤ sampleBitBudget N trials steps := by
  have hh := RAM.sampleWalk_input_bits_bound N trials steps
  convert hh using 1
  dsimp [sampleBitBudget]
  ring

def sampleBitBudgetCode : Code 26 := .seq (product26Code 22 22)
  (.seq (product26Code 2 22) (.seq (product26Code 2 23) (.seq (product26Code 2 25) double26Code)))

def sampleBitBudgetCost (N trials steps : ℕ) : ℕ :=
  8 * N ^ 3 * trials * steps + 4 * N ^ 3 * trials + 4 * N ^ 3 + 4 * N ^ 2 +
    16 * N + 8 * trials + 8 * steps + 49

theorem sampleBitBudgetCode_exec (N trials steps : ℕ) (s : Store 26)
    (h22 : s 22 = Data.unary N) (h23 : s 23 = Data.unary trials) (h25 : s 25 = Data.unary steps) :
    ∃ out, Exec sampleBitBudgetCode s out (sampleBitBudgetCost N trials steps) ∧
      out 0 = Data.unary (sampleBitBudget N trials steps) := by
  obtain ⟨s1, h1, hs1⟩ := product26Code_exec 22 22 (by decide) N N s h22 h22
  obtain ⟨s2, h2, hs2⟩ := product26Code_exec 2 22 (by decide) (N * N) N s1 hs1
    ((h1.frame 22 (by decide)).trans h22)
  have hs2' : s2 2 = Data.unary (N ^ 3) := by convert hs2 using 2; ring
  obtain ⟨s3, h3, hs3⟩ := product26Code_exec 2 23 (by decide) (N ^ 3) trials s2 hs2'
    ((h2.frame 23 (by decide)).trans ((h1.frame 23 (by decide)).trans h23))
  obtain ⟨s4, h4, hs4⟩ := product26Code_exec 2 25 (by decide) (N ^ 3 * trials) steps s3 hs3
    ((h3.frame 25 (by decide)).trans ((h2.frame 25 (by decide)).trans ((h1.frame 25 (by decide)).trans h25)))
  obtain ⟨out, hd, ho⟩ := double26Code_exec (N ^ 3 * trials * steps) s4 hs4
  refine ⟨out, ?_, ho⟩
  have he := Exec.seq h1 (Exec.seq h2 (Exec.seq h3 (Exec.seq h4 hd)))
  convert he using 1
  dsimp [sampleBitBudgetCost]
  ring

end GeneralizedSorting.Machine
