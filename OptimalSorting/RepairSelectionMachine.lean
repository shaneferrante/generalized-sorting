import OptimalSorting.RepairValidMachine

namespace OptimalSorting.RepairProcedures
open GeneralizedSorting GeneralizedSorting.Machine Finset
open RepairStateMachine (mask certData certs)
open EdgeMatrixMachine (matrix)
variable {n : ℕ}

def optionVertex (v : Option (Fin n)) := Data.optionUnary (v.map Fin.val)
def selectionContext (s : RepairState n) := Data.pair (Data.unary n) (.pair (matrix s.known) (.pair (mask s.processed) (certs s)))

theorem find_eligible (s : RepairState n) : (List.finRange n).find? (fun u => decide (u∈repairEligible s))=repairSelect s := by
  unfold repairSelect
  split
  next h =>
    let v := (repairEligible s).min' h
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨decide_eq_true (min'_mem _ h),v.val,by simp,by simp [v],?_⟩
    intro j hj
    have hjn : j<n := hj.trans v.isLt
    have nm : (⟨j,hjn⟩ : Fin n)∉repairEligible s := fun hj' => (Nat.not_le_of_lt hj) (min'_le _ _ hj')
    simpa using nm
  next h => exact List.find?_eq_none.mpr (by intro v _; simpa using (fun hv => h ⟨v,hv⟩ : v∉repairEligible s))

/-- The fold input consists of vertex, previous choice, n, known, processed and
certificates. Replacing the choice while counting down selects the least vertex. -/
def eligible : Proc :=
  let v := Route.get 0
  let processed := on (lookup .size) (.cons v (.get 4))
  let c := on (lookup .size) (.cons v (.rest 5))
  let valid := bind c (on certValid (tuple4 (.get 0) (.get 4) (.get 5) (.get 3)))
  conjunction (negate processed) (negate valid)

theorem eligible_ok (s : RepairState n) (u : Fin n) (acc : Data) :
    Computes eligible n (.pair (Data.unary u.val) (.pair acc (selectionContext s))) (Data.bit (decide (u∈repairEligible s))) := by
  let x := Data.pair (Data.unary u.val) (.pair acc (selectionContext s))
  have hp : Computes (on (lookup .size) (.cons (.get 0) (.get 4))) n x (Data.bit (decide (u∈s.processed))) := on_ok _ _ (mask_ok _ _)
  have hc : Computes (on (lookup .size) (.cons (.get 0) (.rest 5))) n x (certData (s.certificates u)) := on_ok _ _ (cert_ok _ _)
  have hv : Computes (on certValid (tuple4 (.get 0) (.get 4) (.get 5) (.get 3))) n (.pair (certData (s.certificates u)) x)
      (Data.bit (decide ((s.certificates u).valid s.known s.processed))) := on_ok _ _ (certValid_ok _ _ _)
  simpa only [eligible,repairEligible,mem_filter,mem_univ,true_and,Bool.decide_and,decide_not] using and_ok (negate_ok hp) (fun _ => negate_ok (bind_ok hc hv))

def selectBody := branch eligible (Route.cons (.get 0) .nil).proc (Route.get 1).proc
def selectVertex := on (descend selectBody .size) (tuple3 (.get 0) .nil .arg)

theorem select_ok (s : RepairState n) : Computes selectVertex n (selectionContext s) (optionVertex (repairSelect s)) := by
  let pred := fun u => decide (u∈repairEligible s)
  let step := fun (u : Fin n) (a : Option (Fin n)) => if pred u then some u else a
  have eq (xs : List (Fin n)) : xs.foldr step none=xs.find? pred := by
    induction xs with
    | nil => rfl
    | cons v xs ih => cases h : pred v <;> simp [step,List.find?,h,ih]
  rw [← find_eligible,← eq]
  apply on_ok
  apply descend_vertices selectBody _ optionVertex none step
  intro u a
  apply if_ok (eligible_ok s u _)
  · intro h; change pred u=true at h; simp only [step,h,if_true]; exact (Route.cons (.get 0) .nil).correct n (.pair (Data.unary u.val) (.pair (optionVertex a) (selectionContext s)))
  · intro h; change pred u=false at h; simp only [step,h,Bool.false_eq_true,if_false]; exact (Route.get 1).correct n (.pair (Data.unary u.val) (.pair (optionVertex a) (selectionContext s)))

def vertexList (vs : List (Fin n)) := Data.list (vs.map (fun v => Data.unary v.val))
def outsideContext (n : ℕ) (T A : Finset (Fin n)) := Data.pair (Data.unary n) (.pair (mask T) (mask A))
def outsideTest := conjunction (on (lookup .size) (.cons (.get 0) (.get 3))) (negate (on (lookup .size) (.cons (.get 0) (.rest 4))))
def outsideBody := branch outsideTest (Route.cons (.get 0) (.get 1)).proc (Route.get 1).proc
def outside := on (descend outsideBody .size) (tuple3 (.get 0) .nil .arg)

theorem outside_ok (s : RepairState n) (u : Fin n) : Computes outside n (outsideContext n (s.remaining u) s.processed) (vertexList (repairOutside s u)) := by
  let env := outsideContext n (s.remaining u) s.processed
  let pred := fun v => decide (v∈s.remaining u ∧ v∉s.processed)
  let step := fun (v : Fin n) (a : List (Fin n)) => if pred v then v::a else a
  have eq (xs : List (Fin n)) : xs.foldr step []=xs.filter pred := by
    induction xs with
    | nil => rfl
    | cons v xs ih => cases h : pred v <;> simp [step,List.filter,h,ih]
  change Computes _ _ _ (vertexList ((List.finRange n).filter pred))
  rw [← eq]; apply on_ok; apply descend_vertices outsideBody env vertexList [] step
  intro v a
  let x := Data.pair (Data.unary v.val) (.pair (vertexList a) env)
  have ht : Computes (on (lookup .size) (.cons (.get 0) (.get 3))) n x (Data.bit (decide (v∈s.remaining u))) := on_ok _ _ (mask_ok _ _)
  have ha : Computes (on (lookup .size) (.cons (.get 0) (.rest 4))) n x (Data.bit (decide (v∈s.processed))) := on_ok _ _ (mask_ok _ _)
  have bit : Computes outsideTest n x (Data.bit (pred v)) := by simpa only [outsideTest,pred,Bool.decide_and,decide_not] using and_ok ht (fun _ => negate_ok ha)
  apply if_ok bit
  · intro h; simpa only [step,h,if_true] using (Route.cons (.get 0) (.get 1)).correct n x
  · intro h; simpa only [step,h,Bool.false_eq_true,if_false] using (Route.get 1).correct n x

end OptimalSorting.RepairProcedures
