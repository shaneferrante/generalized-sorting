import GeneralizedSorting.MachineBoundaryRows

namespace GeneralizedSorting.Machine

def boundaryMultiplyRegisters : Fin 6 → Fin 12 := Fin.castLE (by decide)
theorem boundaryMultiplyRegisters_injective : Function.Injective boundaryMultiplyRegisters := by decide

def boundaryRowBody : Code 12 := .seq (.op (.pair 0 10 7)) (.seq (.op (.copy 1 8))
  (.seq (.op (.clear 2)) (.seq (multiplyAddCode.rename boundaryMultiplyRegisters)
    (.seq boundaryPushLoop (.seq (.op (.pair 7 10 7)) (.op (.right 8 8)))))))
def boundaryRowsLoop : Code 12 := .loop 8 boundaryRowBody

theorem boundaryRowBody_exec (k b : ℕ) (acc : List Data) (s : Store 12)
    (h7 : s 7 = Data.unary k) (h8 : s 8 = Data.unary (b + 1))
    (h9 : s 9 = Data.list acc) (h10 : s 10 = .nil) :
    ∃ out, Exec boundaryRowBody s out ((b + 1) * (8 * k + 16) + 15) ∧
      out 7 = Data.unary (k + 1) ∧ out 8 = Data.unary b ∧
      out 9 = Data.list (List.replicate ((k + 1) * (b + 1)) (Data.unary k) ++ acc) := by
  let a := (Op.pair (0 : Fin 12) 10 7).apply s
  let b1 := (Op.copy (1 : Fin 12) 8).apply a
  let d := (Op.clear (2 : Fin 12)).apply b1
  obtain ⟨small, hm, hm2, _, _⟩ := multiplyAddCode_exec (k + 1) (b + 1) 0 (d ∘ boundaryMultiplyRegisters)
    (by simp [d, b1, a, Op.apply, boundaryMultiplyRegisters, h10, h7, Data.unary])
    (by simpa [d, b1, a, Op.apply, boundaryMultiplyRegisters] using h8)
    (by simp [d, Op.apply, boundaryMultiplyRegisters, Data.unary])
  obtain ⟨mid, he, hp⟩ := hm.rename boundaryMultiplyRegisters boundaryMultiplyRegisters_injective d rfl
  have he2 : mid 2 = Data.unary ((k + 1) * (b + 1)) := by simpa using (congrFun hp 2).trans hm2
  have he7 : mid 7 = Data.unary k := by simpa [d, b1, a, Op.apply] using (he.frame 7 (by decide)).trans h7
  have he8 : mid 8 = Data.unary (b + 1) := by simpa [d, b1, a, Op.apply] using (he.frame 8 (by decide)).trans h8
  have he9 : mid 9 = Data.list acc := by simpa [d, b1, a, Op.apply] using (he.frame 9 (by decide)).trans h9
  have he10 : mid 10 = .nil := by simpa [d, b1, a, Op.apply] using (he.frame 10 (by decide)).trans h10
  obtain ⟨p, hpExec, _, hp9⟩ := boundaryPushLoop_exec ((k + 1) * (b + 1)) (Data.unary k) acc mid he2 he7 he9
  have hp7 := (hpExec.frame 7 (by decide)).trans he7
  have hp8 := (hpExec.frame 8 (by decide)).trans he8
  have hp10 := (hpExec.frame 10 (by decide)).trans he10
  let e := (Op.pair (7 : Fin 12) 10 7).apply p
  let out := (Op.right (8 : Fin 12) 8).apply e
  refine ⟨out, ?_, ?_, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.pair 0 10 7) s) (Exec.seq (Exec.op (.copy 1 8) a)
      (Exec.seq (Exec.op (.clear 2) b1) (Exec.seq he (Exec.seq hpExec
        (Exec.seq (Exec.op (.pair 7 10 7) p) (Exec.op (.right 8 8) e))))))
    convert hh using 1
    ring
  · simp [out, e, Op.apply, hp10, hp7, Data.unary]
  · simp [out, e, Op.apply, hp8, Data.unary, Data.right]
  · simpa [out, e, Op.apply] using hp9

theorem boundaryRowsLoop_exec (N b k : ℕ) (acc : List Data) (s : Store 12)
    (hrel : b = 0 ∨ k + b + 1 = N)
    (h7 : s 7 = Data.unary k) (h8 : s 8 = Data.unary b)
    (h9 : s 9 = Data.list acc) (h10 : s 10 = .nil) :
    ∃ out c, Exec boundaryRowsLoop s out c ∧ c ≤ b * (8 * N ^ 2 + 16 * N + 16) + 1 ∧
      out 8 = .nil ∧ out 9 = Data.list ((boundaryRows N b k).reverse ++ acc) := by
  induction b generalizing k acc s with
  | zero => exact ⟨s, 1, Exec.loop_nil h8, by simp, h8, by simpa [boundaryRows] using h9⟩
  | succ b ih =>
    have hN : k + (b + 1) + 1 = N := hrel.resolve_left (by omega)
    have hw : boundaryWeight N k = (k + 1) * (b + 1) := by
      simp only [boundaryWeight]
      congr 1
      omega
    obtain ⟨mid, hm, hm7, hm8, hm9⟩ := boundaryRowBody_exec k b acc s h7 h8 h9 h10
    have hm10 := (hm.frame 10 (by decide)).trans h10
    obtain ⟨out, c, ho, hc, ho8, ho9⟩ := ih (k + 1)
      (List.replicate ((k + 1) * (b + 1)) (Data.unary k) ++ acc) mid
      (Or.inr (by omega)) hm7 hm8 hm9 hm10
    refine ⟨out, 1 + ((b + 1) * (8 * k + 16) + 15) + c,
      Exec.loop_pair (by simpa only [Data.unary] using h8) hm ho, ?_, ho8, ?_⟩
    · have hmul := Nat.mul_le_mul (show b + 1 ≤ N by omega)
        (show 8 * k + 16 ≤ 8 * N + 16 by omega)
      nlinarith
    · simpa [boundaryRows, hw, List.reverse_append, List.append_assoc] using ho9

def boundaryReverseRegisters : Fin 5 → Fin 12 := ![0, 6, 1, 9, 3]
theorem boundaryReverseRegisters_injective : Function.Injective boundaryReverseRegisters := by decide

/-- Unary N11 is preserved; output6 is the complete weighted boundary table. -/
def boundaryTableCode : Code 12 := .seq (.op (.clear 7)) (.seq (.op (.clear 9))
  (.seq (.op (.clear 10)) (.seq (.op (.right 8 11)) (.seq boundaryRowsLoop
    (.seq (.op (.clear 6)) (restoreLoop.rename boundaryReverseRegisters))))))
def boundaryTableBudget (N : ℕ) : ℕ := 14 * N ^ 3 + 16 * N ^ 2 + 16 * N + 13

theorem boundaryTableCode_exec (N : ℕ) (s : Store 12) (h11 : s 11 = Data.unary N) :
    ∃ out c, Exec boundaryTableCode s out c ∧ c ≤ boundaryTableBudget N ∧
      out 6 = Data.list (boundaryTable N) := by
  let a := (Op.clear (7 : Fin 12)).apply s
  let b := (Op.clear (9 : Fin 12)).apply a
  let d := (Op.clear (10 : Fin 12)).apply b
  let e := (Op.right (8 : Fin 12) 11).apply d
  have he8 : e 8 = Data.unary (N - 1) := by
    cases N <;> simp [e, d, b, a, Op.apply, h11, Data.unary, Data.right]
  obtain ⟨mid, cm, hm, hcm, _, hm9⟩ := boundaryRowsLoop_exec N (N - 1) 0 [] e
    (by omega) (by simp [e, d, b, a, Op.apply, Data.unary]) he8
    (by simp [e, d, b, Op.apply, Data.list]) (by simp [e, d, Op.apply])
  let f := (Op.clear (6 : Fin 12)).apply mid
  obtain ⟨small, hr, _, hr6, _, _⟩ := restoreLoop_exec (boundaryRows N (N - 1) 0).reverse []
    (f ∘ boundaryReverseRegisters)
    (by simpa [f, Op.apply, boundaryReverseRegisters] using hm9)
    (by simp [f, Op.apply, boundaryReverseRegisters, Data.list])
  obtain ⟨out, ho, hp⟩ := hr.rename boundaryReverseRegisters boundaryReverseRegisters_injective f rfl
  refine ⟨out, cm + 6 * (boundaryRows N (N - 1) 0).length + 12, ?_, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.clear 7) s) (Exec.seq (Exec.op (.clear 9) a)
      (Exec.seq (Exec.op (.clear 10) b) (Exec.seq (Exec.op (.right 8 11) d)
        (Exec.seq hm (Exec.seq (Exec.op (.clear 6) mid) ho)))))
    convert hh using 1
    simp only [List.length_reverse]
    omega
  · have hlen := boundaryRows_length N (N - 1) 0
    have hmul := Nat.mul_le_mul_right (8 * N ^ 2 + 16 * N + 16) (Nat.sub_le N 1)
    have hmul2 := Nat.mul_le_mul_right (N ^ 2) (Nat.sub_le N 1)
    simp only [boundaryTableBudget]
    nlinarith
  · simpa [boundaryRows_table] using (congrFun hp 1).trans hr6

end GeneralizedSorting.Machine
