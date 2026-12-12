import GeneralizedSorting.MachineStraightLine
import GeneralizedSorting.GraphEncoding

namespace GeneralizedSorting.Machine

/-- Destructive unary equality. Inputs0/1, Boolean output2, nil3. -/
def equalityBody : Code 4 := .branch 1 (opsCode [.clear 2,.clear 0])
  (opsCode [.right 0 0,.right 1 1])
def equalityLoop : Code 4 := .loop 0 equalityBody

theorem equalityLoop_exec (a b : ℕ) (flag : Bool) (s : Store 4)
    (h0 : s 0 = Data.unary a) (h1 : s 1 = Data.unary b) (h2 : s 2 = Data.bit flag) :
    ∃ out cost, Exec equalityLoop s out cost ∧ cost ≤ 7*a+1 ∧
      out 0 = .nil ∧ out 1 = Data.unary (b-a) ∧ out 2 = Data.bit (flag && decide (a ≤ b)) := by
  induction a generalizing b s with
  | zero => exact ⟨s,1,Exec.loop_nil h0,by simp,h0,by simpa using h1,by simpa using h2⟩
  | succ a ih =>
    cases b with
    | zero =>
      let out := opsRun [.clear (2 : Fin 4),.clear 0] s
      have ho0 : out 0 = .nil := by simp [out,opsRun,Op.apply]
      refine ⟨out,8,Exec.loop_pair h0 (Exec.branch_nil h1 (opsCode_exec _ _)) (Exec.loop_nil ho0),by omega,ho0,?_,?_⟩
      · simpa [out,opsRun,Op.apply] using h1
      · simp [out,opsRun,Op.apply,Data.bit]
    | succ b =>
      let mid := opsRun [.right (0 : Fin 4) 0,.right 1 1] s
      have hm0 : mid 0 = Data.unary a := by simp [mid,opsRun,Op.apply,h0,Data.unary,Data.right]
      have hm1 : mid 1 = Data.unary b := by simp [mid,opsRun,Op.apply,h1,Data.unary,Data.right]
      have hm2 : mid 2 = Data.bit flag := by simpa [mid,opsRun,Op.apply] using h2
      obtain ⟨out,cost,he,hc,ho0,ho1,ho2⟩ := ih b mid hm0 hm1 hm2
      refine ⟨out,7+cost,Exec.loop_pair h0 (Exec.branch_pair h1 (opsCode_exec _ _)) he,by omega,ho0,?_,?_⟩
      · simpa using ho1
      · simpa using ho2

def equalityCode : Code 4 := .seq (opsCode [.clear 3,.pair 2 3 3])
  (.seq equalityLoop (.branch 1 .skip (.op (.clear 2))))

theorem equalityCode_exec (a b : ℕ) (s : Store 4) (h0 : s 0 = Data.unary a) (h1 : s 1 = Data.unary b) :
    ∃ out cost, Exec equalityCode s out cost ∧ cost ≤ 7*a+10 ∧ out 2 = Data.bit (decide (a=b)) := by
  let t := opsRun [.clear (3 : Fin 4),.pair 2 3 3] s
  have ht := opsCode_exec [.clear (3 : Fin 4),.pair 2 3 3] s
  obtain ⟨mid,cost,he,hc,_,hm1,hm2⟩ := equalityLoop_exec a b true t
    (by simpa [t,opsRun,Op.apply] using h0) (by simpa [t,opsRun,Op.apply] using h1)
    (by simp [t,opsRun,Op.apply,Data.bit])
  by_cases hz : b-a=0
  · have hle : b ≤ a := by omega
    have hcmp : (a ≤ b) = (a=b) := propext (by omega)
    refine ⟨mid,cost+9,?_,by omega,?_⟩
    · have hh := Exec.seq ht (Exec.seq he (Exec.branch_nil (b := .op (.clear 2))
        (hm1.trans (by rw [hz]; rfl)) (Exec.skip mid)))
      convert hh using 1
      simp
      omega
    · simpa [hcmp] using hm2
  · have hne : a ≠ b := by omega
    have hpair : mid 1 = .pair .nil (Data.unary (b-a-1)) := by
      rw [hm1,show b-a=(b-a-1)+1 by omega]; rfl
    let out := (Op.clear (2 : Fin 4)).apply mid
    refine ⟨out,cost+9,?_,by omega,?_⟩
    · have hh := Exec.seq ht (Exec.seq he (Exec.branch_pair (a := .skip) hpair (Exec.op (.clear 2) mid)))
      convert hh using 1
      simp
      omega
    · simp [out,Op.apply,hne,Data.bit]

end GeneralizedSorting.Machine
