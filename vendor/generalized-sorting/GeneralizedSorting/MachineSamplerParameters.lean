import GeneralizedSorting.MachineProduct26
import GeneralizedSorting.BoundedExtensionSampler

namespace GeneralizedSorting.Machine

/-- N22 and precision21 produce steps25 and trials23. Every multiplication
and doubling is inlined source code; there is no exponentiation opcode. -/
def samplerParametersCode : Code 26 := .seq (product26Code 22 22)
  (.seq (product26Code 2 2) (.seq (product26Code 2 22)
    (.seq (product26Code 2 21) (.seq (.op (.copy 25 2))
      (.seq (product26Code 2 21) (.seq double26Code (.op (.copy 23 0))))))))

def samplerParametersCost (N p : ℕ) : ℕ :=
  8 * p ^ 2 * N ^ 5 + 4 * p * N ^ 5 + 4 * N ^ 5 + 4 * N ^ 4 +
    12 * N ^ 2 + 16 * N + 16 * p + 63

theorem samplerParametersCode_exec (N p : ℕ) (s : Store 26)
    (h22 : s 22 = Data.unary N) (h21 : s 21 = Data.unary p) :
    ∃ out, Exec samplerParametersCode s out (samplerParametersCost N p) ∧
      out 25 = Data.unary (mixingSteps N p) ∧ out 23 = Data.unary (samplerRetries N p) := by
  obtain ⟨s1, h1, hs1⟩ := product26Code_exec 22 22 (by decide) N N s h22 h22
  have h1' : s1 2 = Data.unary (N ^ 2) := by simpa [pow_two] using hs1
  obtain ⟨s2, h2, hs2⟩ := product26Code_exec 2 2 (by decide) (N ^ 2) (N ^ 2) s1 h1' h1'
  have h2' : s2 2 = Data.unary (N ^ 4) := by convert hs2 using 2; ring
  obtain ⟨s3, h3, hs3⟩ := product26Code_exec 2 22 (by decide) (N ^ 4) N s2 h2'
    ((h2.frame 22 (by decide)).trans ((h1.frame 22 (by decide)).trans h22))
  have h3' : s3 2 = Data.unary (N ^ 5) := by exact hs3
  have h321 : s3 21 = Data.unary p := (h3.frame 21 (by decide)).trans
    ((h2.frame 21 (by decide)).trans ((h1.frame 21 (by decide)).trans h21))
  obtain ⟨s4, h4, hs4⟩ := product26Code_exec 2 21 (by decide) (N ^ 5) p s3 h3' h321
  have h4' : s4 2 = Data.unary (mixingSteps N p) := by simpa [mixingSteps, Nat.mul_comm] using hs4
  let s5 := (Op.copy (25 : Fin 26) 2).apply s4
  have h525 : s5 25 = Data.unary (mixingSteps N p) := by simpa [s5, Op.apply] using h4'
  obtain ⟨s6, h6, hs6⟩ := product26Code_exec 2 21 (by decide) (mixingSteps N p) p s5
    (by simpa [s5, Op.apply] using h4')
    (by simpa [s5, Op.apply] using (h4.frame 21 (by decide)).trans h321)
  obtain ⟨s7, h7, hs7⟩ := double26Code_exec (mixingSteps N p * p) s6 hs6
  let out := (Op.copy (23 : Fin 26) 0).apply s7
  refine ⟨out, ?_, ?_, ?_⟩
  · have he := Exec.seq h1 (Exec.seq h2 (Exec.seq h3 (Exec.seq h4
      (Exec.seq (Exec.op (.copy 25 2) s4) (Exec.seq h6 (Exec.seq h7 (Exec.op (.copy 23 0) s7)))))))
    convert he using 1
    dsimp [samplerParametersCost, mixingSteps]
    ring
  · simpa [out, Op.apply] using (h7.frame 25 (by decide)).trans ((h6.frame 25 (by decide)).trans h525)
  · have hh : s7 0 = Data.unary (samplerRetries N p) := by
      convert hs7 using 2
      unfold samplerRetries
      ring
    simpa [out, Op.apply] using hh

end GeneralizedSorting.Machine
