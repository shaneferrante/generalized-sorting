import OptimalSorting.VisitStackMachine

namespace OptimalSorting.RecursionLevelsMachine
open GeneralizedSorting.Machine Dense
open VisitStackMachine (levels)
def low : Fin 30 → Fin 33 := Fin.castLE (by decide)
theorem low_inj : Function.Injective low := fun _ _ eq => Fin.ext (congrArg (fun j : Fin 33 => j.val) eq)
def body : Code 33 := .seq (opsCode [.copy 0 32,.copy 1 32]) (.seq (StageArithmetic.Operator.mul.code.rename low)
  (opsCode [.pair 31 4 31,.copy 32 4,.right 30 30]))
def setup : List (Op 33) := [.clear 31,.clear 32,.pair 32 31 32,.pair 32 31 32]
def code : Code 33 := .seq (opsCode setup) (.loop 30 body)
def stepBudget (u : ℕ) := StageArithmetic.bound u u u+15

theorem scan (j k u : ℕ) (hu : Q (j+k)≤u) (s : Store 33)
    (h30 : s 30=Data.unary k) (h31 : s 31=levels j) (h32 : s 32=Data.unary (Q j)) :
    ∃ t c, Exec (.loop 30 body) s t c ∧ c≤k*stepBudget u+1 ∧ t 31=levels (j+k) := by
  induction k generalizing j s with
  | zero => exact ⟨s,1,.loop_nil h30,by simp,by simpa using h31⟩
  | succ k ih =>
    let d := opsRun [.copy 0 32,.copy 1 32] s
    have hd : Exec (opsCode [.copy 0 32,.copy 1 32]) s d 5 := opsCode_exec ..
    obtain ⟨a,c,ha,hc,a4⟩ := StageArithmetic.Operator.exec .mul (Q j) (Q j) (d ∘ low) (by exact h32) (by exact h32)
    obtain ⟨b,hb,r⟩ := ha.rename low low_inj d rfl
    change c≤StageArithmetic.bound (Q j) (Q j) (Q j*Q j) at hc
    have b4 : b 4=Data.unary (Q (j+1)) := (congrFun r 4).trans (by simpa [Q_succ,StageArithmetic.Operator.value] using a4)
    let ops : List (Op 33) := [.pair 31 4 31,.copy 32 4,.right 30 30]
    let f := opsRun ops b
    have hf : Exec (opsCode ops) b f 7 := opsCode_exec ..
    have b30 := (hb.frame 30 (by decide)).trans h30
    have b31 := (hb.frame 31 (by decide)).trans h31
    have eq : j+1+k=j+(k+1) := by omega
    obtain ⟨t,l,ht,hl,t31⟩ := ih (j+1) (eq ▸ hu) f
      (by simp [f,ops,opsRun,Op.apply,b30,Data.unary,Data.right])
      (by simp [f,ops,opsRun,Op.apply,b31,b4,levels]) (by exact b4)
    have hj := (DenseBlock.scale_mono (show j≤j+(k+1) by omega)).trans hu
    have hj' := (DenseBlock.scale_mono (show j+1≤j+(k+1) by omega)).trans hu
    have bound : StageArithmetic.bound (Q j) (Q j) (Q j*Q j)≤StageArithmetic.bound u u u := by
      rw [← Q_succ]; unfold StageArithmetic.bound; gcongr
    refine ⟨t,_,Exec.loop_pair h30 (Exec.seq hd (Exec.seq hb hf)) ht,?_,eq ▸ t31⟩
    rw [Nat.succ_mul k]; unfold stepBudget at *; omega

theorem code_exec (k u : ℕ) (hu : Q k≤u) (s : Store 33) (hk : s 30=Data.unary k) :
    ∃ t c, Exec code s t c ∧ c≤k*stepBudget u+11 ∧ t 31=levels k := by
  let d := opsRun setup s
  have hd : Exec (opsCode setup) s d 9 := opsCode_exec ..
  obtain ⟨t,c,ht,hc,t31⟩ := scan 0 k u (by simpa using hu) d hk rfl rfl
  exact ⟨t,_,Exec.seq hd ht,by omega,by simpa using t31⟩

end OptimalSorting.RecursionLevelsMachine
