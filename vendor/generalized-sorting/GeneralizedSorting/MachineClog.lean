import GeneralizedSorting.MachineCompare
import GeneralizedSorting.SamplerProgram

namespace GeneralizedSorting.Machine

def clogCompareRegisters : Fin 4 → Fin 8 := ![0, 1, 6, 2]
def clogDoubleRegisters : Fin 3 → Fin 8 := ![0, 3, 2]
theorem clogCompareRegisters_injective : Function.Injective clogCompareRegisters := by decide
theorem clogDoubleRegisters_injective : Function.Injective clogDoubleRegisters := by decide

/-- Compare power3 against input m7; return flag6 and nil2. -/
def clogCompare : Code 8 := .seq (.op (.copy 0 3))
  (.seq (.op (.copy 1 7)) (compareCode.rename clogCompareRegisters))

theorem clogCompare_exec (p m : ℕ) (s : Store 8)
    (h3 : s 3 = Data.unary p) (h7 : s 7 = Data.unary m) :
    ∃ out c, Exec clogCompare s out c ∧ c ≤ 5 * p + 10 ∧
      out 6 = Data.bit (decide (p < m)) ∧ out 2 = .nil := by
  let a := (Op.copy (0 : Fin 8) 3).apply s
  let b := (Op.copy (1 : Fin 8) 7).apply a
  obtain ⟨small, c, he, hc, ho2, ho3⟩ := compareCode_exec p m (b ∘ clogCompareRegisters)
    (by simp [b, a, Op.apply, clogCompareRegisters, h3])
    (by simp [b, a, Op.apply, clogCompareRegisters, h7])
  obtain ⟨out, hout, hp⟩ := he.rename clogCompareRegisters clogCompareRegisters_injective b rfl
  refine ⟨out, c + 4, ?_, by omega, (congrFun hp 2).trans ho2, (congrFun hp 3).trans ho3⟩
  have hh := Exec.seq (Exec.op (.copy 0 3) s) (Exec.seq (Exec.op (.copy 1 7) a) hout)
  convert hh using 1
  omega

def clogDouble : Code 8 := .seq (.op (.copy 0 3)) (addCode.rename clogDoubleRegisters)
theorem clogDouble_exec (p : ℕ) (s : Store 8) (h3 : s 3 = Data.unary p) :
    ∃ out, Exec clogDouble s out (4 * p + 5) ∧ out 3 = Data.unary (2 * p) ∧ out 2 = .nil := by
  let t := (Op.copy (0 : Fin 8) 3).apply s
  obtain ⟨small, he, _, ho3⟩ := addCode_exec p p (t ∘ clogDoubleRegisters)
    (by simp [t, Op.apply, clogDoubleRegisters, h3])
    (by simp [t, Op.apply, clogDoubleRegisters, h3])
  obtain ⟨out, hout, hp⟩ := he.rename clogDoubleRegisters clogDoubleRegisters_injective t rfl
  have hnil : small 2 = .nil := by
    -- addCode clears this scratch register; use its actual first operation.
    generalize 4 * p + 3 = cost at he
    cases he with
    | seq hc hl =>
      cases hc
      exact (hl.frame 2 (by decide)).trans (by simp [Op.apply])
  refine ⟨out, ?_, by simpa [two_mul] using (congrFun hp 1).trans ho3, (congrFun hp 2).trans hnil⟩
  have hh := Exec.seq (Exec.op (.copy 0 3) s) hout
  convert hh using 1
  omega

def clogBody : Code 8 := .seq clogDouble (.seq (.op (.pair 4 2 4)) clogCompare)
theorem clogBody_exec (p k m : ℕ) (s : Store 8)
    (h3 : s 3 = Data.unary p) (h4 : s 4 = Data.unary k) (h7 : s 7 = Data.unary m) :
    ∃ out c, Exec clogBody s out c ∧ c ≤ 14 * p + 18 ∧
      out 3 = Data.unary (2 * p) ∧ out 4 = Data.unary (k + 1) ∧
      out 6 = Data.bit (decide (2 * p < m)) := by
  obtain ⟨a, ha, ha3, ha2⟩ := clogDouble_exec p s h3
  have ha4 := (ha.frame 4 (by decide)).trans h4
  have ha7 := (ha.frame 7 (by decide)).trans h7
  let b := (Op.pair (4 : Fin 8) 2 4).apply a
  obtain ⟨out, c, he, hc, ho6, _⟩ := clogCompare_exec (2 * p) m b
    (by simpa [b, Op.apply] using ha3) (by simpa [b, Op.apply] using ha7)
  refine ⟨out, 4 * p + c + 8, ?_, by omega, ?_, ?_, ho6⟩
  · have hh := Exec.seq ha (Exec.seq (Exec.op (.pair 4 2 4) a) he)
    convert hh using 1
    omega
  · simpa [b, Op.apply] using (he.frame 3 (by decide)).trans ha3
  · have hh := he.frame 4 (by decide)
    simpa [b, Op.apply, ha2, ha4, Data.unary] using hh

def clogLoop : Code 8 := .loop 6 clogBody
theorem clogLoop_exec (m k t : ℕ) (s : Store 8) (hk : rejectionBits m = k + t)
    (h3 : s 3 = Data.unary (2 ^ k)) (h4 : s 4 = Data.unary k)
    (h6 : s 6 = Data.bit (decide (2 ^ k < m))) (h7 : s 7 = Data.unary m) :
    ∃ out c, Exec clogLoop s out c ∧ c ≤ t * (14 * m + 19) + 1 ∧
      out 3 = Data.unary (rejectionRange m) ∧ out 4 = Data.unary (rejectionBits m) := by
  induction t generalizing k s with
  | zero =>
    have hle : m ≤ 2 ^ k := by simpa only [rejectionRange, hk, Nat.add_zero] using le_rejectionRange m
    have hz : s 6 = .nil := by simpa [Nat.not_lt.mpr hle, Data.bit] using h6
    refine ⟨s, 1, Exec.loop_nil hz, by simp, ?_, ?_⟩
    · simpa [rejectionRange, hk] using h3
    · simpa [hk] using h4
  | succ t ih =>
    have hlt : 2 ^ k < m := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by
      change k < rejectionBits m
      omega)
    obtain ⟨mid, cb, hb, hcb, hm3, hm4, hm6⟩ := clogBody_exec (2 ^ k) k m s h3 h4 h7
    obtain ⟨out, c, he, hc, ho3, ho4⟩ := ih (k + 1) mid (by omega)
      (by simpa [pow_succ, Nat.mul_comm] using hm3) hm4
      (by simpa [pow_succ, Nat.mul_comm] using hm6) ((hb.frame 7 (by decide)).trans h7)
    refine ⟨out, 1 + cb + c, Exec.loop_pair (by simpa [hlt, Data.bit] using h6) hb he, ?_, ho3, ho4⟩
    nlinarith

/-- Computes ceil(log2 m) internally, including m=0,1; m7 is preserved. -/
def clogCode : Code 8 := .seq (.op (.clear 2)) (.seq (.op (.clear 4))
  (.seq (.op (.pair 3 2 2)) (.seq clogCompare clogLoop)))

theorem clogCode_exec (m : ℕ) (s : Store 8) (h7 : s 7 = Data.unary m) :
    ∃ out c, Exec clogCode s out c ∧ c ≤ 14 * m ^ 2 + 19 * m + 23 ∧
      out 3 = Data.unary (rejectionRange m) ∧ out 4 = Data.unary (rejectionBits m) := by
  let a := (Op.clear (2 : Fin 8)).apply s
  let b := (Op.clear (4 : Fin 8)).apply a
  let d := (Op.pair (3 : Fin 8) 2 2).apply b
  obtain ⟨mid, ca, ha, hca, ha6, _⟩ := clogCompare_exec 1 m d
    (by simp [d, b, a, Op.apply, Data.unary]) (by simpa [d, b, a, Op.apply] using h7)
  obtain ⟨out, c, he, hc, ho3, ho4⟩ := clogLoop_exec m 0 (rejectionBits m) mid (by omega)
    (by simpa [d, b, a, Op.apply, Data.unary] using ha.frame 3 (by decide))
    (by simpa [d, b, Op.apply, Data.unary] using ha.frame 4 (by decide))
    (by simpa using ha6) (by simpa [d, b, a, Op.apply] using (ha.frame 7 (by decide)).trans h7)
  refine ⟨out, ca + c + 7, ?_, ?_, ho3, ho4⟩
  · have hh := Exec.seq (Exec.op (.clear 2) s) (Exec.seq (Exec.op (.clear 4) a)
      (Exec.seq (Exec.op (.pair 3 2 2) b) (Exec.seq ha he)))
    convert hh using 1
    omega
  · have hbits := rejectionBits_le m
    nlinarith

end GeneralizedSorting.Machine
