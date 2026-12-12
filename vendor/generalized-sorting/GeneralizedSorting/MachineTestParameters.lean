import GeneralizedSorting.MachineClog
import GeneralizedSorting.MachineProduct26

namespace GeneralizedSorting.Machine

def testClogRegisters : Fin 8 → Fin 26 := Fin.castLE (by decide)
theorem testClogRegisters_injective : Function.Injective testClogRegisters := by decide

def testClogCode (src dest : Fin 26) : Code 26 := .seq (.op (.copy 7 src))
  (.seq (clogCode.rename testClogRegisters) (.op (.copy dest 4)))

theorem testClogCode_exec (src dest : Fin 26) (value : ℕ) (s : Store 26)
    (hi : s src = Data.unary value) :
    ∃ out cost, Exec (testClogCode src dest) s out cost ∧
      cost ≤ 14 * value ^ 2 + 19 * value + 27 ∧ out dest = Data.unary (Nat.clog 2 value) := by
  let a := (Op.copy (7 : Fin 26) src).apply s
  obtain ⟨small, c, he, hc, _, ho4⟩ := clogCode_exec value (a ∘ testClogRegisters)
    (by simpa [a, Op.apply, testClogRegisters] using hi)
  obtain ⟨mid, hm, hp⟩ := he.rename testClogRegisters testClogRegisters_injective a rfl
  let out := (Op.copy dest (4 : Fin 26)).apply mid
  refine ⟨out, c + 4, ?_, by omega, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 7 src) s) (Exec.seq hm (Exec.op (.copy dest 4) mid))
    convert hh using 1
    omega
  · simpa [out, Op.apply, testClogRegisters, rejectionBits] using (congrFun hp 4).trans ho4

def testSampleCount (R confidence : ℕ) : ℕ := R * Nat.clog 2 confidence
def testSampleBits (m R confidence : ℕ) : ℕ := testSampleCount R confidence * (Nat.clog 2 R * rejectionBits m)

/-- Public m19,R20,confidence21; outputs count23,trials15,bits25. -/
def testParametersCode : Code 26 := .seq (testClogCode 20 15)
  (.seq (testClogCode 21 24) (.seq (product26Code 20 24) (.seq (.op (.copy 23 2))
    (.seq (testClogCode 19 24) (.seq (product26Code 15 24)
      (.seq (product26Code 2 23) (.op (.copy 25 2))))))))

def testParametersBudget (m R confidence : ℕ) : ℕ :=
  14 * (m ^ 2 + R ^ 2 + confidence ^ 2) + 19 * (m + R + confidence) +
    confidence * (4 * R + 8) + m * (4 * R + 8) + (R * confidence) * (4 * (R * m) + 8) + 117

theorem testParametersCode_exec (m R confidence : ℕ) (s : Store 26)
    (h19 : s 19 = Data.unary m) (h20 : s 20 = Data.unary R) (h21 : s 21 = Data.unary confidence) :
    ∃ out cost, Exec testParametersCode s out cost ∧ cost ≤ testParametersBudget m R confidence ∧
      out 23 = Data.unary (testSampleCount R confidence) ∧ out 15 = Data.unary (Nat.clog 2 R) ∧
      out 25 = Data.unary (testSampleBits m R confidence) := by
  obtain ⟨a, ca, ha, hca, ha15⟩ := testClogCode_exec 20 15 R s h20
  obtain ⟨b, cb, hb, hcb, hb24⟩ := testClogCode_exec 21 24 confidence a ((ha.frame 21 (by decide)).trans h21)
  have hb20 := (hb.frame 20 (by decide)).trans ((ha.frame 20 (by decide)).trans h20)
  obtain ⟨c, hc, hc2⟩ := product26Code_exec 20 24 (by decide) R (Nat.clog 2 confidence) b hb20 hb24
  let d := (Op.copy (23 : Fin 26) 2).apply c
  have hd23 : d 23 = Data.unary (testSampleCount R confidence) := by simpa [d, Op.apply, testSampleCount] using hc2
  have hd19 : d 19 = Data.unary m := by
    simpa [d, Op.apply] using (hc.frame 19 (by decide)).trans ((hb.frame 19 (by decide)).trans ((ha.frame 19 (by decide)).trans h19))
  obtain ⟨e, ce, he, hce, he24⟩ := testClogCode_exec 19 24 m d hd19
  have he15 : e 15 = Data.unary (Nat.clog 2 R) := by
    simpa [d, Op.apply] using (he.frame 15 (by decide)).trans ((hc.frame 15 (by decide)).trans ((hb.frame 15 (by decide)).trans ha15))
  obtain ⟨f, hf, hf2⟩ := product26Code_exec 15 24 (by decide) (Nat.clog 2 R) (Nat.clog 2 m) e he15 he24
  have hf23 := (hf.frame 23 (by decide)).trans ((he.frame 23 (by decide)).trans hd23)
  obtain ⟨g, hg, hg2⟩ := product26Code_exec 2 23 (by decide) (Nat.clog 2 R * Nat.clog 2 m)
    (testSampleCount R confidence) f hf2 hf23
  let out := (Op.copy (25 : Fin 26) 2).apply g
  refine ⟨out, ca + cb + ce + (Nat.clog 2 confidence * (4 * R + 8) + 9) +
    (Nat.clog 2 m * (4 * Nat.clog 2 R + 8) + 9) +
    (testSampleCount R confidence * (4 * (Nat.clog 2 R * Nat.clog 2 m) + 8) + 9) + 9, ?_, ?_, ?_, ?_, ?_⟩
  · have hh := Exec.seq ha (Exec.seq hb (Exec.seq hc (Exec.seq (Exec.op (.copy 23 2) c)
      (Exec.seq he (Exec.seq hf (Exec.seq hg (Exec.op (.copy 25 2) g)))))))
    convert hh using 1
    omega
  · have hm : Nat.clog 2 m ≤ m := rejectionBits_le m
    have hR : Nat.clog 2 R ≤ R := rejectionBits_le R
    have hconf : Nat.clog 2 confidence ≤ confidence := rejectionBits_le confidence
    have hp1 := Nat.mul_le_mul_right (4 * R + 8) hconf
    have hp2 := Nat.mul_le_mul hm (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hR) 8)
    have hp3 := Nat.mul_le_mul (Nat.mul_le_mul_left R hconf)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.mul_le_mul hR hm)) 8)
    dsimp only [testParametersBudget, testSampleCount] at *
    nlinarith
  · simpa [out, Op.apply] using (hg.frame 23 (by decide)).trans hf23
  · simpa [out, Op.apply] using (hg.frame 15 (by decide)).trans ((hf.frame 15 (by decide)).trans he15)
  · simpa [out, Op.apply, testSampleBits, rejectionBits, Nat.mul_comm] using hg2

theorem testSampleCount_bound (R confidence : ℕ) : testSampleCount R confidence ≤ R * confidence :=
  Nat.mul_le_mul_left R (rejectionBits_le confidence)

theorem testSampleBits_bound (m R confidence : ℕ) : testSampleBits m R confidence ≤ R ^ 2 * confidence * m := by
  have hh := Nat.mul_le_mul (testSampleCount_bound R confidence)
    (Nat.mul_le_mul (rejectionBits_le R) (rejectionBits_le m))
  unfold testSampleBits
  convert hh using 1
  ring

end GeneralizedSorting.Machine
