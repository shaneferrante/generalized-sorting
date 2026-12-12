import GeneralizedSorting.MachineProduct26
import GeneralizedSorting.BalancedPrediction
import GeneralizedSorting.RamArrayRun
import GeneralizedSorting.RamReadData
import GeneralizedSorting.MachinePacking

namespace GeneralizedSorting.Machine

/-- Unrolled fixed-literal construction; n is a compile-time code parameter. -/
def unaryPushCode {R : ℕ} (dst zero : Fin R) : ℕ → Code R
  | 0 => .skip
  | n + 1 => .seq (.op (.pair dst zero dst)) (unaryPushCode dst zero n)

theorem unaryPushCode_exec {R : ℕ} (dst zero : Fin R) (hne : dst ≠ zero)
    (n base : ℕ) (s : Store R) (hd : s dst = Data.unary base) (hz : s zero = .nil) :
    ∃ out, Exec (unaryPushCode dst zero n) s out (2 * n + 1) ∧
      out dst = Data.unary (base + n) ∧ out zero = .nil := by
  induction n generalizing base s with
  | zero => exact ⟨s, Exec.skip s, by simpa using hd, hz⟩
  | succ n ih =>
    let a := (Op.pair dst zero dst).apply s
    obtain ⟨out, he, ho, hzout⟩ := ih (base + 1) a
      (by simp [a, Op.apply, hd, hz, Data.unary]) (by simp [a, Op.apply, Ne.symm hne, hz])
    refine ⟨out, ?_, ?_, hzout⟩
    · have hh := Exec.seq (Exec.op (.pair dst zero dst) s) he
      convert hh using 1
      omega
    · convert ho using 2
      omega

def unaryConstantCode {R : ℕ} (dst zero : Fin R) (n : ℕ) : Code R :=
  .seq (.op (.clear zero)) (.seq (.op (.clear dst)) (unaryPushCode dst zero n))

theorem unaryConstantCode_exec {R : ℕ} (dst zero : Fin R) (hne : dst ≠ zero) (n : ℕ) (s : Store R) :
    ∃ out, Exec (unaryConstantCode dst zero n) s out (2 * n + 5) ∧ out dst = Data.unary n := by
  let a := (Op.clear zero).apply s
  let b := (Op.clear dst).apply a
  obtain ⟨out, he, ho, _⟩ := unaryPushCode_exec dst zero hne n 0 b
    (by simp [b, Op.apply, Data.unary]) (by simp [b, a, Op.apply, Ne.symm hne])
  refine ⟨out, ?_, by simpa using ho⟩
  have hh := Exec.seq (Exec.op (.clear zero) s) (Exec.seq (Exec.op (.clear dst) a) he)
  convert hh using 1
  omega

def product34Registers : Fin 26 → Fin 34 := Fin.castLE (by decide)
theorem product34Registers_injective : Function.Injective product34Registers := by decide
def product34Code (a b : Fin 26) : Code 34 := (product26Code a b).rename product34Registers
theorem product34Code_exec (a b : Fin 26) (hb : b ≠ 0) (x y : ℕ) (s : Store 34)
    (hx : s (product34Registers a) = Data.unary x) (hy : s (product34Registers b) = Data.unary y) :
    ∃ out, Exec (product34Code a b) s out (y * (4 * x + 8) + 9) ∧ out 2 = Data.unary (x * y) := by
  obtain ⟨small, he, ho⟩ := product26Code_exec a b hb x y (s ∘ product34Registers) hx hy
  obtain ⟨out, hr, hp⟩ := he.rename product34Registers product34Registers_injective s rfl
  exact ⟨out, hr, (congrFun hp 2).trans ho⟩

/-- N22 and confidence32 are public inputs; count28 and precision29 are
computed with fixed code. Q19 is preserved. Constants64/16 are unrolled code. -/
def predictionParametersCode : Code 34 := .seq (product34Code 22 22)
  (.seq (.op (.copy 25 2)) (.seq (.op (.copy 23 32)) (.seq (product34Code 25 23)
    (.seq (.op (.copy 23 2)) (.seq (unaryConstantCode 25 0 64)
      (.seq (product34Code 25 23) (.seq (.op (.copy 28 2)) (unaryConstantCode 29 0 16))))))))

def predictionParametersCost (N confidence : ℕ) : ℕ :=
  268 * N ^ 2 * confidence + 8 * confidence + 4 * N ^ 2 + 8 * N + 209

set_option maxRecDepth 5000 in
theorem predictionParametersCode_exec (N confidence : ℕ) (s : Store 34)
    (h22 : s 22 = Data.unary N) (h32 : s 32 = Data.unary confidence) :
    ∃ out, Exec predictionParametersCode s out (predictionParametersCost N confidence) ∧
      out 28 = Data.unary (predictionSampleCount N confidence) ∧ out 29 = Data.unary 16 := by
  obtain ⟨a, ha, ha2⟩ := product34Code_exec 22 22 (by decide) N N s h22 h22
  let b := (Op.copy (25 : Fin 34) 2).apply a
  let d := (Op.copy (23 : Fin 34) 32).apply b
  obtain ⟨e, he, he2⟩ := product34Code_exec 25 23 (by decide) (N * N) confidence d
    (by simp [d, b, Op.apply, product34Registers, ha2])
    (by simpa [d, b, Op.apply, product34Registers] using (ha.frame 32 (by decide)).trans h32)
  let f := (Op.copy (23 : Fin 34) 2).apply e
  obtain ⟨g, hg, hg25⟩ := unaryConstantCode_exec (25 : Fin 34) 0 (by decide) 64 f
  have hg23 : g 23 = Data.unary (N * N * confidence) := by
    simpa [f, Op.apply] using (hg.frame 23 (by decide)).trans he2
  obtain ⟨i, hi, hi2⟩ := product34Code_exec 25 23 (by decide) 64 (N * N * confidence) g hg25 hg23
  let j := (Op.copy (28 : Fin 34) 2).apply i
  obtain ⟨out, hout, hout29⟩ := unaryConstantCode_exec (29 : Fin 34) 0 (by decide) 16 j
  refine ⟨out, ?_, ?_, hout29⟩
  · have hh := Exec.seq ha (Exec.seq (Exec.op (.copy 25 2) a) (Exec.seq (Exec.op (.copy 23 32) b)
      (Exec.seq he (Exec.seq (Exec.op (.copy 23 2) e) (Exec.seq hg
        (Exec.seq hi (Exec.seq (Exec.op (.copy 28 2) i) hout)))))))
    convert hh using 1
    unfold predictionParametersCost
    ring
  · have hh := hout.frame 28 (by decide)
    have hv : 64 * (N * N * confidence) = predictionSampleCount N confidence := by unfold predictionSampleCount; ring
    simpa [j, Op.apply, hv] using hh.trans hi2

end GeneralizedSorting.Machine
