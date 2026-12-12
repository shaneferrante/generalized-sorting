import OptimalSorting.SampledCoarseMachine
import GeneralizedSorting.MachinePredictionParameters

namespace OptimalSorting.CoarseCountMachine
open GeneralizedSorting.Machine SampledCoarseMachine

def doubleCode : Code 30 := .seq (opsCode [.copy 0 29,.copy 1 29])
  (.seq (addCode.rename (low (by decide))) (opsCode [.copy 29 1,.right 4 4]))

theorem double_exec (x k : ℕ) (s : Store 30) (h29 : s 29 = Data.unary x) (h4 : s 4 = Data.unary (k+1)) :
    ∃ t, Exec doubleCode s t (4*x+15) ∧ t 29 = Data.unary (2*x) ∧ t 4 = Data.unary k := by
  let ops : List (Op 30) := [.copy 0 29,.copy 1 29]
  let a := opsRun ops s
  have ha : Exec (opsCode ops) s a 5 := opsCode_exec ..
  obtain ⟨u,hu,_,hu1⟩ := addCode_exec x x (a ∘ low (by decide))
    (by simp [low,Function.comp_apply,a,ops,opsRun,Op.apply,h29])
    (by simp [low,Function.comp_apply,a,ops,opsRun,Op.apply,h29])
  obtain ⟨b,hb,hr⟩ := hu.rename _ (low_inj _) a rfl
  have hb1 : b 1 = Data.unary (x+x) := (congrFun hr 1).trans hu1
  have hb4 := (hb.frame 4 (by decide)).trans ((ha.frame 4 (by decide)).trans h4)
  let ops' : List (Op 30) := [.copy 29 1,.right 4 4]
  have ht : Exec (opsCode ops') b (opsRun ops' b) 5 := opsCode_exec ..
  refine ⟨opsRun ops' b,?_,by simp [ops',opsRun,Op.apply,hb1,two_mul],by simp [ops',opsRun,Op.apply,hb4,Data.unary,Data.right]⟩
  have hh := Exec.seq ha (Exec.seq hb ht)
  convert hh using 1; omega

theorem scale_loop (k x : ℕ) (s : Store 30) (h4 : s 4 = Data.unary k) (h29 : s 29 = Data.unary x) :
    ∃ t c, Exec (.loop 4 doubleCode) s t c ∧ c ≤ k*(4*(2^k*x)+16)+1 ∧ t 29 = Data.unary (2^k*x) := by
  induction k generalizing x s with
  | zero => exact ⟨s,1,Exec.loop_nil h4,by simp,by simpa using h29⟩
  | succ k ih =>
    obtain ⟨a,ha,ha29,ha4⟩ := double_exec x k s h29 h4
    obtain ⟨t,c,ht,hc,ho⟩ := ih _ a ha4 ha29
    have hid : 2^k*(2*x) = 2^(k+1)*x := by rw [pow_succ,Nat.mul_assoc]
    rw [hid] at hc ho
    refine ⟨t,_,Exec.loop_pair h4 ha ht,?_,ho⟩
    have hh : x ≤ 2^(k+1)*x := Nat.le_mul_of_pos_left _ (by positivity)
    rw [Nat.succ_mul k]; omega

def code : Code 30 := .seq (unaryConstantCode 4 3 87) (.seq (.op (.copy 29 27)) (.loop 4 doubleCode))

def count (n : ℕ) := Coarse.sampleSize Partial.coarseDenominator n

theorem count_eq (n : ℕ) : count n = 2^87*n := by
  unfold count Coarse.sampleSize Partial.coarseDenominator
  norm_num

def budget (n : ℕ) := 87*(4*count n+16)+183

set_option maxRecDepth 10000 in
theorem code_exec (n : ℕ) (s : Store 30) (h27 : s 27 = Data.unary n) :
    ∃ t c, Exec code s t c ∧ c ≤ budget n ∧ t 29 = Data.unary (count n) := by
  obtain ⟨a,ha,ha4⟩ := unaryConstantCode_exec (4 : Fin 30) 3 (by decide) 87 s
  let b := (Op.copy (29 : Fin 30) 27).apply a
  have hb : Exec (.op (.copy 29 27)) a b 1 := Exec.op _ _
  obtain ⟨t,c,ht,hc,ho⟩ := scale_loop 87 n b ((hb.frame 4 (by decide)).trans ha4)
    (by simpa [b,Op.apply] using (ha.frame 27 (by decide)).trans h27)
  rw [← count_eq] at hc ho
  refine ⟨t,_,Exec.seq ha (Exec.seq hb ht),?_,ho⟩
  unfold budget; omega

end OptimalSorting.CoarseCountMachine
