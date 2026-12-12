import GeneralizedSorting.MachineRetry
import GeneralizedSorting.TestSampling

namespace GeneralizedSorting.Machine

/-- Convert the explicit optional unary retry result10 to a unary index,
using the public fallback in13. -/
def testFallbackCode : Code 14 := .branch 10 (.op (.copy 10 13)) (.op (.left 10 10))

theorem testFallbackCode_exec {m : ℕ} (value : Option (Fin m)) (fallback : Fin m)
    (s : Store 14) (h10 : s 10 = Data.optionUnary (value.map Fin.val))
    (h13 : s 13 = Data.unary fallback.val) :
    ∃ out, Exec testFallbackCode s out 2 ∧ out 10 = Data.unary (value.getD fallback).val := by
  cases value with
  | none =>
    refine ⟨_, Exec.branch_nil h10 (Exec.op (.copy 10 13) s), ?_⟩
    simpa [Op.apply] using h13
  | some v =>
    refine ⟨_, Exec.branch_pair h10 (Exec.op (.left 10 10) s), ?_⟩
    simp [Op.apply, h10, Data.optionUnary, Data.left]

def testDrawCode : Code 14 := .seq (retryCode.rename Fin.castSucc) testFallbackCode

theorem testDrawCode_exec (m R : ℕ) (fallback : Fin m) (tape : ℕ → Fin 2)
    (offset finish : ℕ) (tail : List Data)
    (hspace : offset + Nat.clog 2 R * rejectionBits m ≤ finish) (s : Store 14)
    (h7 : s 7 = Data.unary m) (h8 : s 8 = tapeData tape offset finish tail)
    (h12 : s 12 = Data.unary (Nat.clog 2 R)) (h13 : s 13 = Data.unary fallback.val) :
    ∃ out cost, Exec testDrawCode s out cost ∧
      out 10 = Data.unary (((testDrawProgram m R fallback).run tape offset).1.val) ∧
      out 8 = tapeData tape ((testDrawProgram m R fallback).run tape offset).2 finish tail ∧
      cost ≤ Nat.clog 2 R * (30 * m ^ 2 + 56 * m + 59) + 6 := by
  obtain ⟨small, cr, hr, hcr, hr10, hr8⟩ := retryCode_exec m (Nat.clog 2 R) tape offset finish tail hspace
    (s ∘ Fin.castSucc) h7 h8 h12
  obtain ⟨mid, hm, hp⟩ := hr.rename Fin.castSucc (Fin.castSucc_injective 13) s rfl
  obtain ⟨out, ho, ho10⟩ := testFallbackCode_exec ((boundedUniformProgram m (Nat.clog 2 R)).run tape offset).1
    fallback mid ((congrFun hp 10).trans hr10) ((hm.frame 13 (by decide)).trans h13)
  refine ⟨out, 1 + cr + 2, Exec.seq hm ho, ?_, ?_, ?_⟩
  · simpa only [testDrawProgram, BitProgram.run_map] using ho10
  · simpa only [testDrawProgram, BitProgram.run_map] using (ho.frame 8 (by decide)).trans ((congrFun hp 8).trans hr8)
  · dsimp only [retryBudget, trialBudget] at hcr
    have heq : 30 * m ^ 2 + 56 * m + 55 + 4 = 30 * m ^ 2 + 56 * m + 59 := by omega
    rw [heq] at hcr
    omega

end GeneralizedSorting.Machine
