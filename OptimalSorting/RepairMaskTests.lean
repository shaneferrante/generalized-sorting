import OptimalSorting.RepairTables

namespace OptimalSorting.RepairProcedures
open GeneralizedSorting.Machine Finset
open RepairStateMachine (mask)
variable {n : ℕ}

/-- Scan a mask for a bit of the specified value. The Boolean accumulator is
already true when an earlier cell has matched. -/
def scanBody (want : Bool) : Code 3 := .seq (opsCode [.left 2 0,.right 0 0]) (.branch 2
  (if want then .skip else .op (.pair 1 2 2)) (if want then .op (.copy 1 2) else .skip))
def scanCode (want : Bool) : Code 3 := .seq (.op (.clear 1)) (.loop 0 (scanBody want))
def containsBit (want : Bool) : Proc := call (by decide) [] (scanCode want) 1 (9*.size+3)

theorem scan_loop (want : Bool) (xs : List Bool) (acc : Bool) (s : Store 3)
    (hs : s 0=Data.list (xs.map Data.bit)) (ha : s 1=Data.bit acc) :
    ∃ t c, Exec (.loop 0 (scanBody want)) s t c ∧ c≤9*xs.length+1 ∧ t 1=Data.bit (acc || decide (want∈xs)) := by
  induction xs generalizing s acc with
  | nil => exact ⟨s,1,Exec.loop_nil hs,by decide,by simpa using ha⟩
  | cons b xs ih =>
    let ops : List (Op 3) := [.left 2 0,.right 0 0]
    let a := opsRun ops s
    have he : Exec (opsCode ops) s a 5 := opsCode_exec ..
    have a0 : a 0=Data.list (xs.map Data.bit) := by simp [a,ops,opsRun,Op.apply,hs,Data.list,Data.right]
    have a2 : a 2=Data.bit b := by simp [a,ops,opsRun,Op.apply,hs,Data.list,Data.left]
    have step : ∃ t, Exec (scanBody want) s t 8 ∧ t 0=Data.list (xs.map Data.bit) ∧ t 1=Data.bit (acc || decide (want=b)) := by
      cases want <;> cases b
      all_goals first
        | refine ⟨_,Exec.seq he (Exec.branch_nil a2 (Exec.op _ a)),by exact a0,?_⟩
        | refine ⟨_,Exec.seq he (Exec.branch_pair a2 (Exec.skip _)),a0,?_⟩
        | refine ⟨_,Exec.seq he (Exec.branch_nil a2 (Exec.skip _)),a0,?_⟩
        | refine ⟨_,Exec.seq he (Exec.branch_pair a2 (Exec.op _ a)),by exact a0,?_⟩
      all_goals simp_all [Op.apply,a,ops,opsRun,Data.bit]
    obtain ⟨u,hu,u0,u1⟩ := step
    obtain ⟨t,d,ht,hd,t1⟩ := ih _ u u0 u1
    exact ⟨t,_,Exec.loop_pair hs hu ht,by simp only [List.length_cons]; omega,
      by simpa only [List.mem_cons,Bool.decide_or,Bool.or_assoc] using t1⟩

theorem contains_ok (want : Bool) (A : Finset (Fin n)) :
    Computes (containsBit want) n (mask A) (Data.bit (decide (want∈remainingBits A))) := by
  apply call_ok _ _ _ _ _ _ _ (by decide)
  intro s h
  let a := opsRun ([] : List (Op 32)) s ∘ low (r:=3) (by decide)
  let d := (Op.clear (1:Fin 3)).apply a
  obtain ⟨t,c,ht,hc,t1⟩ := scan_loop want (remainingBits A) false d h rfl
  refine ⟨t,_,Exec.seq (Exec.op (.clear 1) a) ht,?_,by simpa using t1⟩
  change 1+1+c≤9*n+3; rw [remainingBits_length] at hc; omega

theorem has_ok (A : Finset (Fin n)) : Computes (containsBit true) n (mask A) (Data.bit (decide A.Nonempty)) := by
  have eq : true∈remainingBits A ↔ A.Nonempty := by simp [remainingBits,Finset.Nonempty]
  simpa only [eq] using contains_ok true A

theorem unfinished_ok (A : Finset (Fin n)) : Computes (containsBit false) n (mask A) (Data.bit (decide (A≠univ))) := by
  have eq : false∈remainingBits A ↔ A≠univ := by simp [remainingBits,Finset.eq_univ_iff_forall]
  simpa only [eq] using contains_ok false A

end OptimalSorting.RepairProcedures
