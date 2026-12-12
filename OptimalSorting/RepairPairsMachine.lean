import OptimalSorting.RepairSelectionMachine

namespace OptimalSorting.RepairProcedures
open GeneralizedSorting GeneralizedSorting.Machine Finset
open RepairStateMachine (mask)
open EdgeMatrixMachine (matrix)
variable {n : ℕ}

def pairList (xs : List (Fin n × Fin n)) := Data.list (xs.map SplitMachine.arcData)
def candidatesContext (Q : Finset (Fin n × Fin n)) (A T : Finset (Fin n)) :=
  Data.pair (Data.unary n) (.pair (matrix Q) (.pair (mask A) (mask T)))

def candidateTest : Proc :=
  let v := Route.get 2
  let w := Route.get 0
  let inT := fun x => on (lookup .size) (.cons x (.rest 7))
  conjunction (on less (.cons v w)) (conjunction (inT v) (conjunction (inT w)
    (on pairValid (tuple5 (.get 5) (.get 6) (.get 4) v w))))

def candidateBody : Proc := branch candidateTest (Route.cons (.cons (.get 2) (.get 0)) (.get 1)).proc (Route.get 1).proc
def candidateRow : Proc := on (descend candidateBody .size) (tuple3 (.get 2) (.get 1) .arg)
def candidates : Proc := on (descend candidateRow .size) (tuple3 (.get 0) .nil .arg)

theorem candidates_ok (s : RepairState n) (u : Fin n) :
    Computes candidates n (candidatesContext s.known s.processed (s.remaining u)) (pairList (repairPairs s u)) := by
  let T := s.remaining u
  let A := s.processed
  let Q := s.known
  let env := candidatesContext Q A T
  let pred := fun (v w : Fin n) => decide (v<w ∧ v∈T ∧ w∈T ∧ (RepairCertificate.pair v w).valid Q A)
  let step := fun (v w : Fin n) (acc : List (Fin n × Fin n)) => if pred v w then (v,w)::acc else acc
  let row := fun v (acc : List (Fin n × Fin n)) => (List.finRange n).foldr (step v) acc
  have inner (v : Fin n) (xs : List (Fin n)) (acc : List (Fin n × Fin n)) :
      xs.foldr (step v) acc=((xs.map fun w => (v,w)).filter (fun p => pred p.1 p.2))++acc := by
    induction xs with
    | nil => rfl
    | cons w xs ih => cases h : pred v w <;> simp [step,h,ih]
  have outer (xs : List (Fin n)) : xs.foldr row []=
      (xs.flatMap (fun v => (List.finRange n).map fun w => (v,w))).filter (fun p => pred p.1 p.2) := by
    induction xs with
    | nil => rfl
    | cons v xs ih => rw [List.foldr_cons,ih,List.flatMap_cons,List.filter_append]; apply inner
  change Computes _ _ _ (pairList (((List.finRange n).flatMap (fun v => (List.finRange n).map fun w => (v,w))).filter _))
  rw [← outer]
  apply on_ok; apply descend_vertices candidateRow env pairList [] row
  intro v acc
  let outerIn := Data.pair (Data.unary v.val) (.pair (pairList acc) env)
  apply on_ok; apply descend_vertices candidateBody outerIn pairList acc (step v)
  intro w a
  let x := Data.pair (Data.unary w.val) (.pair (pairList a) outerIn)
  have lt : Computes (on less (.cons (.get 2) (.get 0))) n x (Data.bit (decide (v<w))) := on_ok _ _ (less_ok v w)
  have hv : Computes (on (lookup .size) (.cons (.get 2) (.rest 7))) n x (Data.bit (decide (v∈T))) := on_ok _ _ (mask_ok T v)
  have hw : Computes (on (lookup .size) (.cons (.get 0) (.rest 7))) n x (Data.bit (decide (w∈T))) := on_ok _ _ (mask_ok T w)
  have hc : Computes (on pairValid (tuple5 (.get 5) (.get 6) (.get 4) (.get 2) (.get 0))) n x
      (Data.bit (decide ((RepairCertificate.pair v w).valid Q A))) := on_ok _ _ (pairValid_ok Q A v w)
  have bit : Computes candidateTest n x (Data.bit (pred v w)) := by
    simpa only [candidateTest,pred,Bool.decide_and] using and_ok lt (fun _ => and_ok hv (fun _ => and_ok hw (fun _ => hc)))
  apply if_ok bit
  · intro h; simpa only [step,h,if_true] using (Route.cons (.cons (.get 2) (.get 0)) (.get 1)).correct n x
  · intro h; simpa only [step,h,Bool.false_eq_true,if_false] using (Route.get 1).correct n x

end OptimalSorting.RepairProcedures
