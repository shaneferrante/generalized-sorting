import GeneralizedSorting.MachineBinaryBody
import GeneralizedSorting.SamplerProgram

namespace GeneralizedSorting.Machine

def binaryLoop : Code 7 := .loop 5 binaryBody

theorem binaryLoop_exec (bs : List (Fin 2)) (tail : List Data) (a p M : ℕ) (s : Store 7)
    (hbound : p * 2 ^ bs.length ≤ M)
    (h1 : s 1 = Data.unary a) (h3 : s 3 = Data.unary p)
    (h4 : s 4 = Data.list (bs.map (fun b => Data.unary b.val) ++ tail))
    (h5 : s 5 = Data.unary bs.length) :
    ∃ out c, Exec binaryLoop s out c ∧ c ≤ bs.length * (8 * M + 19) + 1 ∧
      out 1 = Data.unary (a + p * bitListValue bs) ∧
      out 3 = Data.unary (p * 2 ^ bs.length) ∧ out 4 = Data.list tail ∧ out 5 = .nil := by
  induction bs generalizing a p s with
  | nil => exact ⟨s, 1, Exec.loop_nil h5, by simp, by simpa [bitListValue] using h1,
      by simpa using h3, h4, h5⟩
  | cons b bs ih =>
    obtain ⟨mid, cb, hb, hcb, hm1, hm3, hm4, hm5⟩ := binaryBody_exec b
      (bs.map (fun j => Data.unary j.val) ++ tail) a p bs.length s h1 h3 h4 h5
    have hrec : (2 * p) * 2 ^ bs.length ≤ M := by
      simpa only [List.length_cons, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hbound
    have hpM : p ≤ M := by
      have hh : 1 ≤ 2 ^ (b :: bs).length := Nat.one_le_pow _ _ (by decide)
      nlinarith
    obtain ⟨out, c, he, hc, ho1, ho3, ho4, ho5⟩ := ih (a + b.val * p) (2 * p) mid hrec hm1 hm3 hm4 hm5
    refine ⟨out, 1 + cb + c, Exec.loop_pair (by simpa [Data.unary] using h5) hb he, ?_, ?_, ?_, ho4, ho5⟩
    · simp only [List.length_cons]
      nlinarith
    · rw [ho1, bitListValue]
      congr 1
      ring
    · simpa [List.length_cons, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using ho3

/-- Count5 and bit-list cursor4 are inputs; value1 and unread cursor4 are outputs. -/
def binaryReadCode : Code 7 := .seq (.op (.clear 1)) (.seq (.op (.clear 2))
  (.seq (.op (.pair 3 2 2)) binaryLoop))

theorem binaryReadCode_exec (bs : List (Fin 2)) (tail : List Data) (M : ℕ) (s : Store 7)
    (hbound : 2 ^ bs.length ≤ M)
    (h4 : s 4 = Data.list (bs.map (fun b => Data.unary b.val) ++ tail))
    (h5 : s 5 = Data.unary bs.length) :
    ∃ out c, Exec binaryReadCode s out c ∧ c ≤ bs.length * (8 * M + 19) + 7 ∧
      out 1 = Data.unary (bitListValue bs) ∧ out 4 = Data.list tail := by
  let a := (Op.clear (1 : Fin 7)).apply s
  let b := (Op.clear (2 : Fin 7)).apply a
  let d := (Op.pair (3 : Fin 7) 2 2).apply b
  obtain ⟨out, c, he, hc, ho1, _, ho4, _⟩ := binaryLoop_exec bs tail 0 1 M d
    (by simpa using hbound) (by simp [d, b, a, Op.apply, Data.unary])
    (by simp [d, b, Op.apply, Data.unary]) (by simpa [d, b, a, Op.apply] using h4)
    (by simpa [d, b, a, Op.apply] using h5)
  refine ⟨out, c + 6, ?_, by omega, by simpa using ho1, ho4⟩
  have hh := Exec.seq (Exec.op (.clear 1) s) (Exec.seq (Exec.op (.clear 2) a)
    (Exec.seq (Exec.op (.pair 3 2 2) b) he))
  convert hh using 1
  omega

theorem binaryReadCode_trial {m : ℕ} (hm : 0 < m) (digits : Fin (rejectionBits m) → Fin 2)
    (tail : List Data) (s : Store 7)
    (h4 : s 4 = Data.list ((List.ofFn digits).map (fun b => Data.unary b.val) ++ tail))
    (h5 : s 5 = Data.unary (rejectionBits m)) :
    ∃ out c, Exec binaryReadCode s out c ∧ c ≤ 16 * m ^ 2 + 19 * m + 7 ∧
      out 1 = Data.unary (binaryValue digits).val ∧ out 4 = Data.list tail := by
  obtain ⟨out, c, he, hc, ho1, ho4⟩ := binaryReadCode_exec (List.ofFn digits) tail (2 * m) s
    (by simpa only [List.length_ofFn] using rejectionRange_le_twice m hm) h4
    (by simpa using h5)
  refine ⟨out, c, he, ?_, by simpa only [bitListValue_ofFn] using ho1, ho4⟩
  have hbits := rejectionBits_le m
  simp only [List.length_ofFn] at hc
  nlinarith

theorem rejectionRange_le_twice_add_one (m : ℕ) : rejectionRange m ≤ 2 * m + 1 := by
  by_cases hm : m = 0
  · simp [hm, rejectionRange, rejectionBits]
  · exact (rejectionRange_le_twice m (Nat.pos_of_ne_zero hm)).trans (by omega)

theorem binaryReadCode_trial_all (m : ℕ) (digits : Fin (rejectionBits m) → Fin 2)
    (tail : List Data) (s : Store 7)
    (h4 : s 4 = Data.list ((List.ofFn digits).map (fun b => Data.unary b.val) ++ tail))
    (h5 : s 5 = Data.unary (rejectionBits m)) :
    ∃ out c, Exec binaryReadCode s out c ∧ c ≤ 16 * m ^ 2 + 27 * m + 7 ∧
      out 1 = Data.unary (binaryValue digits).val ∧ out 4 = Data.list tail := by
  obtain ⟨out, c, he, hc, ho1, ho4⟩ := binaryReadCode_exec (List.ofFn digits) tail (2 * m + 1) s
    (by simpa only [List.length_ofFn] using rejectionRange_le_twice_add_one m) h4
    (by simpa using h5)
  refine ⟨out, c, he, ?_, by simpa only [bitListValue_ofFn] using ho1, ho4⟩
  have hbits := rejectionBits_le m
  simp only [List.length_ofFn] at hc
  nlinarith

end GeneralizedSorting.Machine
