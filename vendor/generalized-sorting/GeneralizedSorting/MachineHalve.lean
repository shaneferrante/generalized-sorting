import GeneralizedSorting.MachineArithmetic
import GeneralizedSorting.GraphEncoding

namespace GeneralizedSorting.Machine

def halveToggle : Code 4 := .branch 2 (.op (.pair 2 3 3))
  (.seq (.op (.clear 2)) (.op (.pair 1 3 1)))
def halveBody : Code 4 := .seq halveToggle (.op (.right 0 0))
def halveLoop : Code 4 := .loop 0 halveBody

theorem halveBody_exec (j total : ℕ) (s : Store 4)
    (h0 : s 0 = Data.unary (j + 1)) (h1 : s 1 = Data.unary (total / 2))
    (h2 : s 2 = Data.bit (total % 2 == 1)) (h3 : s 3 = .nil) :
    ∃ out c, Exec halveBody s out c ∧ c ≤ 6 ∧ out 0 = Data.unary j ∧
      out 1 = Data.unary ((total + 1) / 2) ∧ out 2 = Data.bit ((total + 1) % 2 == 1) := by
  have hm := Nat.mod_lt total (by decide : 0 < 2)
  by_cases hp : total % 2 = 1
  · let a := (Op.clear (2 : Fin 4)).apply s
    let b := (Op.pair (1 : Fin 4) 3 1).apply a
    let out := (Op.right (0 : Fin 4) 0).apply b
    refine ⟨out, 6, ?_, by omega, ?_, ?_, ?_⟩
    · exact Exec.seq (Exec.branch_pair (by simpa [hp, Data.bit] using h2)
        (Exec.seq (Exec.op (.clear 2) s) (Exec.op (.pair 1 3 1) a))) (Exec.op (.right 0 0) b)
    · simp [out, b, a, Op.apply, h0, Data.unary, Data.right]
    · have he : (total + 1) / 2 = total / 2 + 1 := by omega
      simp [out, b, a, Op.apply, h1, h3, he, Data.unary]
    · have he : (total + 1) % 2 = 0 := by omega
      simp [out, b, a, Op.apply, he, Data.bit]
  · have hz : total % 2 = 0 := by omega
    let a := (Op.pair (2 : Fin 4) 3 3).apply s
    let out := (Op.right (0 : Fin 4) 0).apply a
    refine ⟨out, 4, ?_, by omega, ?_, ?_, ?_⟩
    · exact Exec.seq (Exec.branch_nil (by simpa [hz, Data.bit] using h2)
        (Exec.op (.pair 2 3 3) s)) (Exec.op (.right 0 0) a)
    · simp [out, a, Op.apply, h0, Data.unary, Data.right]
    · have he : (total + 1) / 2 = total / 2 := by omega
      simpa [out, a, Op.apply, he] using h1
    · have he : (total + 1) % 2 = 1 := by omega
      simp [out, a, Op.apply, h3, he, Data.bit]

theorem halveLoop_exec (j total : ℕ) (s : Store 4)
    (h0 : s 0 = Data.unary j) (h1 : s 1 = Data.unary (total / 2))
    (h2 : s 2 = Data.bit (total % 2 == 1)) (h3 : s 3 = .nil) :
    ∃ out c, Exec halveLoop s out c ∧ c ≤ 7 * j + 1 ∧ out 0 = .nil ∧
      out 1 = Data.unary ((total + j) / 2) ∧ out 2 = Data.bit ((total + j) % 2 == 1) := by
  induction j generalizing total s with
  | zero => exact ⟨s, 1, Exec.loop_nil h0, by simp, h0, by simpa using h1, by simpa using h2⟩
  | succ j ih =>
    obtain ⟨mid, cb, hb, hcb, hb0, hb1, hb2⟩ := halveBody_exec j total s h0 h1 h2 h3
    obtain ⟨out, c, ho, hc, ho0, ho1, ho2⟩ := ih (total + 1) mid hb0 hb1 hb2 ((hb.frame 3 (by decide)).trans h3)
    refine ⟨out, 1 + cb + c, Exec.loop_pair (by simpa only [Data.unary] using h0) hb ho, by omega, ho0, ?_, ?_⟩
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ho1
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ho2

def halveCode : Code 4 := .seq (.op (.clear 1)) (.seq (.op (.clear 2)) (.seq (.op (.clear 3)) halveLoop))

theorem halveCode_exec (j : ℕ) (s : Store 4) (h0 : s 0 = Data.unary j) :
    ∃ out c, Exec halveCode s out c ∧ c ≤ 7 * j + 7 ∧
      out 1 = Data.unary (j / 2) ∧ out 2 = Data.bit (j % 2 == 1) := by
  let a := (Op.clear (1 : Fin 4)).apply s
  let b := (Op.clear (2 : Fin 4)).apply a
  let d := (Op.clear (3 : Fin 4)).apply b
  obtain ⟨out, c, he, hc, _, ho1, ho2⟩ := halveLoop_exec j 0 d
    (by simpa [d, b, a, Op.apply] using h0) (by simp [d, b, a, Op.apply, Data.unary])
    (by simp [d, b, Op.apply, Data.bit]) (by simp [d, Op.apply])
  refine ⟨out, c + 6, ?_, by omega, by simpa using ho1, by simpa using ho2⟩
  have hh := Exec.seq (Exec.op (.clear 1) s) (Exec.seq (Exec.op (.clear 2) a) (Exec.seq (Exec.op (.clear 3) b) he))
  convert hh using 1
  omega

end GeneralizedSorting.Machine
