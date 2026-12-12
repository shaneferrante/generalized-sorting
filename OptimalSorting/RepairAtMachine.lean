import OptimalSorting.RepairDrawAction
import OptimalSorting.RepairMaskTests

namespace OptimalSorting.RepairEffects
open Model GeneralizedSorting Machine Finset
open RepairProcedures (Proc Computes Route on on_ok tuple3 tuple4 tuple5 packed)
open RepairStateMachine (mask)
variable {n : ℕ} {G : Graph n}

def row := on (RepairProcedures.lookup .size) (.cons (.get 0) (.get 6))
def has := RepairProcedures.seq row (RepairProcedures.containsBit true)
def getOutside := RepairProcedures.bind row (on RepairProcedures.outside (tuple3 (.get 2) (.get 0) (.get 6)))
def getPairs := RepairProcedures.bind row (on RepairProcedures.candidates (tuple4 (.get 2) (.get 5) (.get 6) (.get 0)))
def getMaximum := RepairProcedures.bind row (on RepairProcedures.maximum (tuple4 (.get 5) (.get 6) (.get 2) (.get 0)))

theorem row_ok (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u : Fin n) (t : ℕ) :
    Computes row n (atContext P s u t) (mask (s.remaining u)) := on_ok _ _ (RepairProcedures.remaining_ok s u)

def maxProgram (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u : Fin n) : QueryProgram (Repair.graph G) (Option (RepairState n)) :=
  match repairMaximum s.known s.processed (s.remaining u) with
  | none => .ret none
  | some v => (repairMaximumAction P s u v).map some
def maxCode := decideWith getMaximum (lift RepairProcedures.zero) (wrap (route
  (.cons (.get 2) (tuple5 (.get 1) (.fst (.get 0)) (.fst (.get 0)) (.get 4) (.rest 5))) maximumAction))

theorem max_code (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u : Fin n) (trials : ℕ) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    Implements maxCode h bits i (atContext P s u trials) (maxProgram P s u) (optionData packed) := by
  have test : Computes getMaximum n (atContext P s u trials) (RepairProcedures.optionVertex (repairMaximum s.known s.processed (s.remaining u))) :=
    RepairProcedures.bind_ok (row_ok P s u trials) (on_ok _ _ (RepairProcedures.maximum_ok _ _ _))
  cases hz : repairMaximum s.known s.processed (s.remaining u) with
  | none =>
    rw [hz] at test; simp only [maxProgram,hz]
    exact decide_ok test (fun _ => ret_ok (RepairProcedures.zero_ok _ _)) (by intro _ _ eq; cases eq)
  | some v =>
    rw [hz] at test; simp only [maxProgram,hz]
    exact decide_ok test (by intro eq; cases eq) (fun _ _ _ => wrap_ok (route_ok _ (maximum_ok P s u v v h bits i)))

def pairProgram (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u : Fin n) (trials : ℕ) :=
  if repairPairs s u=[] then maxProgram P s u else drawAction (repairPairs s u) trials (fun e => repairPairAction P s u e.1 e.2)
def pairCode := decideWith getPairs (route (.rest 1) maxCode) (draw .pair)

theorem pair_code (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u : Fin n) (trials : ℕ) (hk : trials≤9*(n+1)) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    Implements pairCode h bits i (atContext P s u trials) (pairProgram P s u trials) (optionData packed) := by
  let xs := repairPairs s u
  have test : Computes getPairs n (atContext P s u trials) (RepairProcedures.pairList xs) :=
    RepairProcedures.bind_ok (row_ok P s u trials) (on_ok _ _ (RepairProcedures.candidates_ok s u))
  apply decide_ok test
  · intro nil
    have he : xs=[] := by cases hh : xs with | nil => rfl | cons p ps => rw [hh] at nil; cases nil
    rw [pairProgram,if_pos he]; exact route_ok _ (max_code P s u trials h bits i)
  · intro a b eq
    have ne : xs≠[] := by intro nil; rw [nil] at eq; cases eq
    rw [pairProgram,if_neg ne]; exact draw_ok P s u trials .pair xs (repairPairs_length s u) hk h bits i

def outsideProgram (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u : Fin n) (trials : ℕ) :=
  if repairOutside s u=[] then pairProgram P s u trials else drawAction (repairOutside s u) trials (repairSingleAction P s u)
def outsideCode := decideWith getOutside (route (.rest 1) pairCode) (draw .single)

theorem outside_code (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u : Fin n) (trials : ℕ) (hk : trials≤9*(n+1)) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    Implements outsideCode h bits i (atContext P s u trials) (outsideProgram P s u trials) (optionData packed) := by
  let xs := repairOutside s u
  have test : Computes getOutside n (atContext P s u trials) (RepairProcedures.vertexList xs) :=
    RepairProcedures.bind_ok (row_ok P s u trials) (on_ok _ _ (RepairProcedures.outside_ok s u))
  apply decide_ok test
  · intro nil
    have he : xs=[] := by cases hh : xs with | nil => rfl | cons v vs => rw [hh] at nil; cases nil
    rw [outsideProgram,if_pos he]; exact route_ok _ (pair_code P s u trials hk h bits i)
  · intro a b eq
    have ne : xs≠[] := by intro nil; rw [nil] at eq; cases eq
    have size := repairOutside_length s u
    have sq : n≤n^2 := by cases n <;> simp [Nat.pow_succ]
    rw [outsideProgram,if_neg ne]; exact draw_ok P s u trials .single xs (size.trans sq) hk h bits i

def emptyAccept := on RepairProcedures.accept (tuple3 (.get 2) (.get 1) (.rest 5))
def atVertex := decideWith has (lift (RepairProcedures.pair emptyAccept RepairProcedures.zero)) (route (.rest 1) outsideCode)

theorem at_ok (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u : Fin n) (trials : ℕ) (hk : trials≤9*(n+1)) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    Implements atVertex h bits i (atContext P s u trials) (repairAt P trials s u) (optionData packed) := by
  have test : Computes has n (atContext P s u trials) (Data.bit (decide (s.remaining u).Nonempty)) :=
    RepairProcedures.seq_ok (row_ok P s u trials) (RepairProcedures.has_ok _)
  apply boolCase test
  · intro hz; rw [repairAt,if_pos (Finset.not_nonempty_iff_eq_empty.mp (of_decide_eq_false hz))]
    exact ret_ok (RepairProcedures.pair_ok (on_ok _ _ (RepairProcedures.accept_ok s u)) (RepairProcedures.zero_ok _ _))
  · intro hz; rw [repairAt,if_neg (of_decide_eq_true hz).ne_empty]
    exact route_ok _ (outside_code P s u trials hk h bits i)

def stepContext (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (trials : ℕ) :=
  Data.pair (Data.unary n) (.pair (Data.unary trials) (.pair (EdgeMatrixMachine.matrix P.arcs) (packed s)))
def select := on RepairProcedures.selectVertex (tuple4 (.get 0) (.get 3) (.get 4) (.rest 6))
def step := decideWith select (lift RepairProcedures.zero) (route (.cons (.fst (.get 0)) (.rest 1)) atVertex)

theorem step_ok (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (trials : ℕ) (hk : trials≤9*(n+1)) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    Implements step h bits i (stepContext P s trials) (repairStep P trials s) (optionData packed) := by
  have test : Computes select n (stepContext P s trials) (RepairProcedures.optionVertex (repairSelect s)) := on_ok _ _ (RepairProcedures.select_ok s)
  cases hz : repairSelect s with
  | none =>
    rw [hz] at test; simp only [repairStep,hz]
    exact decide_ok test (fun _ => ret_ok (RepairProcedures.zero_ok _ _)) (by intro _ _ eq; cases eq)
  | some u =>
    rw [hz] at test; simp only [repairStep,hz]
    exact decide_ok test (by intro eq; cases eq) (fun _ _ _ => route_ok _ (at_ok P s u trials hk h bits i))

end OptimalSorting.RepairEffects
