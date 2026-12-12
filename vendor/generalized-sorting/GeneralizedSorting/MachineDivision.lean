import GeneralizedSorting.MachineStraightLine
import GeneralizedSorting.MachineArithmetic

namespace GeneralizedSorting.Machine

/-- Consume one numerator token. The positive countdown resets to divisor1
and increments quotient4 when a full group has been consumed. -/
def divisionBody : Code 6 := .seq (opsCode [.right 2 2,.right 3 3])
  (.branch 3 (opsCode [.pair 4 5 4,.copy 3 1]) .skip)
def divisionLoop : Code 6 := .loop 2 divisionBody

theorem divisionLoop_exec (a b r q : ℕ) (hb : 0 < b) (hr : 0 < r) (hrb : r ≤ b)
    (s : Store 6) (h1 : s 1 = Data.unary b) (h2 : s 2 = Data.unary a)
    (h3 : s 3 = Data.unary r) (h4 : s 4 = Data.unary q) (h5 : s 5 = .nil) :
    ∃ out cost, Exec divisionLoop s out cost ∧ cost ≤ 13*a+1 ∧
      out 4 = Data.unary (q+(a+(b-r))/b) := by
  induction a generalizing r q s with
  | zero =>
    have hd : (b-r)/b = 0 := Nat.div_eq_of_lt (by omega)
    exact ⟨s,1,Exec.loop_nil h2,by omega,by simpa [hd] using h4⟩
  | succ a ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    let t := opsRun [.right (2 : Fin 6) 2,.right 3 3] s
    have ht := opsCode_exec [.right (2 : Fin 6) 2,.right 3 3] s
    have ht2 : t 2 = Data.unary a := by simp [t,opsRun,Op.apply,h2,Data.unary,Data.right]
    have ht3 : t 3 = Data.unary r := by simp [t,opsRun,Op.apply,h3,Data.unary,Data.right]
    have ht1 : t 1 = Data.unary b := (ht.frame _ (by decide)).trans h1
    have ht4 : t 4 = Data.unary q := (ht.frame _ (by decide)).trans h4
    have ht5 : t 5 = .nil := (ht.frame _ (by decide)).trans h5
    cases r with
    | zero =>
      let mid := opsRun [.pair (4 : Fin 6) 5 4,.copy 3 1] t
      have hm := opsCode_exec [.pair (4 : Fin 6) 5 4,.copy 3 1] t
      have hm3 : mid 3 = Data.unary b := by simp [mid,opsRun,Op.apply,ht1]
      have hm4 : mid 4 = Data.unary (q+1) := by simp [mid,opsRun,Op.apply,ht4,ht5,Data.unary]
      obtain ⟨out,c,he,hc,ho⟩ := ih b (q+1) hb (by omega) mid
        ((hm.frame _ (by decide)).trans ht1) ((hm.frame _ (by decide)).trans ht2) hm3 hm4 ((hm.frame _ (by decide)).trans ht5)
      have body : Exec divisionBody s mid 12 := Exec.seq ht (Exec.branch_nil ht3 hm)
      refine ⟨out,c+13,?_,by omega,?_⟩
      · have hh := Exec.loop_pair h2 body he
        convert hh using 1
        omega
      · have heq : a+1+(b-1)=a+b := by omega
        rw [heq,Nat.add_div_right a hb]
        simpa only [Nat.sub_self,Nat.add_zero,Nat.zero_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ho
    | succ r =>
      obtain ⟨out,c,he,hc,ho⟩ := ih (r+1) q (by omega) (by omega) t ht1 ht2 ht3 ht4 ht5
      have body : Exec divisionBody s t 8 := Exec.seq ht (Exec.branch_pair ht3 (Exec.skip t))
      refine ⟨out,c+9,?_,by omega,?_⟩
      · have hh := Exec.loop_pair h2 body he
        convert hh using 1
        omega
      · have heq : a+(b-(r+1))=a+1+(b-(r+1+1)) := by omega
        simpa only [heq] using ho

/-- Inputs0/1 are preserved; output4 is natural division, including b=0. -/
def divisionCode : Code 6 := .seq (opsCode [.copy 2 0,.copy 3 1,.clear 4,.clear 5])
  (.branch 1 .skip divisionLoop)

theorem divisionCode_exec (a b : ℕ) (s : Store 6) (h0 : s 0 = Data.unary a) (h1 : s 1 = Data.unary b) :
    ∃ out cost, Exec divisionCode s out cost ∧ cost ≤ 13*a+12 ∧
      out 4 = Data.unary (a/b) ∧ out 0 = s 0 ∧ out 1 = s 1 := by
  let t := opsRun [.copy (2 : Fin 6) 0,.copy 3 1,.clear 4,.clear 5] s
  have ht := opsCode_exec [.copy (2 : Fin 6) 0,.copy 3 1,.clear 4,.clear 5] s
  have ht1 : t 1 = Data.unary b := (ht.frame _ (by decide)).trans h1
  have ht2 : t 2 = Data.unary a := by simp [t,opsRun,Op.apply,h0]
  have ht3 : t 3 = Data.unary b := by simp [t,opsRun,Op.apply,h1]
  by_cases hb : b=0
  · have he : Exec divisionCode s t 12 := Exec.seq ht (Exec.branch_nil (ht1.trans (by rw [hb]; rfl)) (Exec.skip t))
    exact ⟨t,12,he,by omega,by simp [t,opsRun,Op.apply,hb,Data.unary],he.frame _ (by decide),he.frame _ (by decide)⟩
  · obtain ⟨out,c,he,hc,ho⟩ := divisionLoop_exec a b b 0 (by omega) (by omega) (by omega) t ht1 ht2 ht3 rfl rfl
    have hp : t 1 = .pair .nil (Data.unary (b-1)) := by
      rw [ht1,show b=b-1+1 by omega]
      rfl
    have whole : Exec divisionCode s out (c+11) := by
      have hh := Exec.seq ht (Exec.branch_pair (a := .skip) hp he)
      convert hh using 1
      simp
      omega
    exact ⟨out,c+11,whole,by omega,by simpa using ho,whole.frame _ (by decide),whole.frame _ (by decide)⟩

end GeneralizedSorting.Machine

