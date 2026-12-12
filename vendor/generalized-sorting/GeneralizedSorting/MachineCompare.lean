import GeneralizedSorting.MachineArithmetic
import GeneralizedSorting.GraphEncoding

namespace GeneralizedSorting.Machine

def compareBody : Code 4 := .branch 1 (.op (.clear 0))
  (.seq (.op (.right 0 0)) (.op (.right 1 1)))
def compareLoop : Code 4 := .loop 0 compareBody

theorem compareLoop_exec (a b : ℕ) (s : Store 4)
    (h0 : s 0 = Data.unary a) (h1 : s 1 = Data.unary b) :
    ∃ out c, Exec compareLoop s out c ∧ c ≤ 5 * a + 1 ∧
      out 0 = .nil ∧ out 1 = Data.unary (b - a) := by
  induction a generalizing b s with
  | zero => exact ⟨s, 1, Exec.loop_nil h0, by simp, h0, by simpa using h1⟩
  | succ a ih =>
    cases b with
    | zero =>
      let out := (Op.clear (0 : Fin 4)).apply s
      have ho0 : out 0 = .nil := by simp [out, Op.apply]
      refine ⟨out, 4, ?_, by omega, ho0, ?_⟩
      · exact Exec.loop_pair h0 (Exec.branch_nil h1 (Exec.op (.clear 0) s)) (Exec.loop_nil ho0)
      · simpa [out, Op.apply] using h1
    | succ b =>
      let t := (Op.right (0 : Fin 4) 0).apply s
      let mid := (Op.right (1 : Fin 4) 1).apply t
      have hm0 : mid 0 = Data.unary a := by simp [mid, t, Op.apply, h0, Data.unary, Data.right]
      have hm1 : mid 1 = Data.unary b := by simp [mid, t, Op.apply, h1, Data.unary, Data.right]
      obtain ⟨out, c, he, hc, ho0, ho1⟩ := ih b mid hm0 hm1
      refine ⟨out, 5 + c, ?_, by omega, ho0, by simpa using ho1⟩
      exact Exec.loop_pair h0 (Exec.branch_pair h1
        (Exec.seq (Exec.op (.right 0 0) s) (Exec.op (.right 1 1) t))) he

/-- Destructive unary less-than test: inputs0/1, exact Boolean output2, nil3. -/
def compareCode : Code 4 := .seq (.op (.clear 3)) (.seq compareLoop
  (.branch 1 (.op (.clear 2)) (.op (.pair 2 3 3))))

theorem compareCode_exec (a b : ℕ) (s : Store 4)
    (h0 : s 0 = Data.unary a) (h1 : s 1 = Data.unary b) :
    ∃ out c, Exec compareCode s out c ∧ c ≤ 5 * a + 6 ∧
      out 2 = Data.bit (decide (a < b)) ∧ out 3 = .nil := by
  let t := (Op.clear (3 : Fin 4)).apply s
  obtain ⟨mid, c, he, hc, _, hm1⟩ := compareLoop_exec a b t
    (by simpa [t, Op.apply] using h0) (by simpa [t, Op.apply] using h1)
  have hm3 : mid 3 = .nil := by simpa [t, Op.apply] using he.frame 3 (by decide)
  by_cases hab : a < b
  · have hpos : 0 < b - a := by omega
    have hpair : mid 1 = .pair .nil (Data.unary (b - a - 1)) := by
      rw [hm1, show b - a = (b - a - 1) + 1 by omega, Data.unary]
      simp
    let out := (Op.pair (2 : Fin 4) 3 3).apply mid
    refine ⟨out, c + 5, ?_, by omega, ?_, ?_⟩
    · have hh := Exec.seq (Exec.op (.clear 3) s) (Exec.seq he
        (Exec.branch_pair (a := .op (.clear 2)) hpair (Exec.op (.pair 2 3 3) mid)))
      convert hh using 1
      omega
    · simp [out, Op.apply, hm3, hab, Data.bit]
    · simpa [out, Op.apply] using hm3
  · have hz : b - a = 0 := by omega
    let out := (Op.clear (2 : Fin 4)).apply mid
    refine ⟨out, c + 5, ?_, by omega, ?_, ?_⟩
    · have hh := Exec.seq (Exec.op (.clear 3) s) (Exec.seq he
        (Exec.branch_nil (b := .op (.pair 2 3 3)) (by simpa [hz] using hm1) (Exec.op (.clear 2) mid)))
      convert hh using 1
      omega
    · simp [out, Op.apply, hab, Data.bit]
    · simpa [out, Op.apply] using hm3

end GeneralizedSorting.Machine
