import GeneralizedSorting.MachinePublicInitialRank
import GeneralizedSorting.MachineSamplerParameters

namespace GeneralizedSorting.Machine

def samplerSetupCode : Code 26 := .seq publicInitialRankCode samplerParametersCode
def samplerSetupBudget (N p : ℕ) : ℕ := publicInitialRankBudget N + samplerParametersCost N p + 1

set_option maxRecDepth 4000 in
theorem samplerSetupCode_exec {N : ℕ} (Q : Finset (Fin N × Fin N))
    (h : Nonempty (Extension Q)) (p : ℕ) (s : Store 26)
    (h19 : s 19 = columnsData (directedColumns Q)) (h21 : s 21 = Data.unary p)
    (h22 : s 22 = Data.unary N) :
    ∃ out c, Exec samplerSetupCode s out c ∧ c ≤ samplerSetupBudget N p ∧
      out 20 = Data.list (rankValues (initialExtension Q h).val) ∧
      out 25 = Data.unary (mixingSteps N p) ∧ out 23 = Data.unary (samplerRetries N p) := by
  obtain ⟨a, ca, ha, hca, ha20⟩ := publicInitialRankCode_exec Q h s h19 h22
  obtain ⟨out, hb, hb25, hb23⟩ := samplerParametersCode_exec N p a
    ((ha.frame 22 (by decide)).trans h22) ((ha.frame 21 (by decide)).trans h21)
  refine ⟨out, 1 + ca + samplerParametersCost N p, Exec.seq ha hb, ?_, ?_, hb25, hb23⟩
  · dsimp [samplerSetupBudget]
    omega
  · exact (hb.frame 20 (by decide)).trans ha20

def samplerGuardCode : Code 26 := .seq (.op (.copy 0 22)) (.op (.right 0 0))

theorem samplerGuardCode_exec (N : ℕ) (s : Store 26) (h22 : s 22 = Data.unary N) :
    ∃ out, Exec samplerGuardCode s out 3 ∧ out 0 = Data.unary (N - 1) := by
  let a := (Op.copy (0 : Fin 26) 22).apply s
  let out := (Op.right (0 : Fin 26) 0).apply a
  refine ⟨out, Exec.seq (Exec.op _ _) (Exec.op _ _), ?_⟩
  cases N <;> simp [out, a, Op.apply, h22, Data.unary, Data.right]

end GeneralizedSorting.Machine
