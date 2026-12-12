import OptimalSorting.RepairAtMachine

namespace OptimalSorting.RepairEffects
open Model GeneralizedSorting Machine Finset
open RepairProcedures (Proc Computes Route on on_ok tuple3 tuple4 tuple5 packed)
variable {n : ℕ} {G : Graph n}

def tickProgram (P : PredictedEdges (Repair.graph G)) (trials : ℕ) : Option (RepairState n) → QueryProgram (Repair.graph G) (Option (RepairState n))
  | none => .ret none
  | some s => if s.processed=univ then .ret (some s) else repairStep P trials s

def conclude : Option (RepairState n) → Option (RepairState n)
  | none => none
  | some s => if s.processed=univ then some s else none

def iteration (P : PredictedEdges (Repair.graph G)) (trials : ℕ) : ℕ → Option (RepairState n) → QueryProgram (Repair.graph G) (Option (RepairState n))
  | 0,x => .ret (conclude x)
  | k+1,x => (tickProgram P trials x).bind (iteration P trials k)

theorem iteration_none (P : PredictedEdges (Repair.graph G)) (trials k : ℕ) :
    iteration P trials k none=.ret none := by induction k <;> simp_all [iteration,tickProgram,conclude,QueryProgram.bind]

theorem iteration_some (P : PredictedEdges (Repair.graph G)) (trials k : ℕ) (s : RepairState n) :
    iteration P trials k (some s)=repairLoop P trials k s := by
  induction k generalizing s with
  | zero => by_cases full : s.processed=univ <;> simp [iteration,conclude,repairLoop,full]
  | succ k ih =>
    by_cases full : s.processed=univ
    · simp only [iteration,tickProgram,full,if_true,QueryProgram.bind,ih,repairLoop]
      cases k <;> simp [repairLoop,full]
    · simp only [iteration,tickProgram,repairLoop,full,if_false]
      congr 1; funext z; cases z with
      | some a => exact ih a
      | none => exact iteration_none .. 

def envData (P : PredictedEdges (Repair.graph G)) (trials : ℕ) :=
  Data.pair (Data.unary n) (.pair (Data.unary trials) (EdgeMatrixMachine.matrix P.arcs))
def resumeState : Route := tuple4 (.get 1) (.get 2) (.rest 3) (.fst (.get 0))
def unfinished := on (RepairProcedures.containsBit false) (.get 4)
def existing := lift (Route.cons (.rest 4) .nil).proc
def tickState := decideWith unfinished existing (route (.rest 1) step)
def tick := headCase (lift RepairProcedures.zero) (route resumeState tickState)
def finalState := RepairProcedures.branch unfinished RepairProcedures.zero (Route.cons (.rest 3) .nil).proc
def finishIter := RepairProcedures.branch (Route.get 0).proc (on finalState resumeState) RepairProcedures.zero

theorem tick_ok (P : PredictedEdges (Repair.graph G)) (trials : ℕ) (hk : trials≤9*(n+1)) (x : Option (RepairState n))
    (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    Implements tick h bits i (.pair (optionData packed x) (envData P trials)) (tickProgram P trials x) (optionData packed) := by
  cases x with
  | none =>
    apply case_exec _ (by intro _ _ eq; cases eq)
    intro _; exact ret_ok (RepairProcedures.zero_ok _ _)
  | some s =>
    apply case_exec (by intro h; cases h)
    intro _ _ _; apply route_ok
    have test : Computes unfinished n (stepContext P s trials) (Data.bit (decide (s.processed≠univ))) := on_ok _ _ (RepairProcedures.unfinished_ok _)
    apply boolCase test
    · intro hn; have full := Classical.not_not.mp (of_decide_eq_false hn)
      rw [tickProgram,if_pos full]; exact ret_ok ((Route.cons (.rest 4) .nil).correct n _)
    · intro hn; rw [tickProgram,if_neg (of_decide_eq_true hn)]
      exact route_ok _ (step_ok P s trials hk h bits i)

theorem conclude_ok (P : PredictedEdges (Repair.graph G)) (trials : ℕ) (x : Option (RepairState n)) :
    Computes finishIter n (.pair (optionData packed x) (envData P trials)) (optionData packed (conclude x)) := by
  cases x with
  | none =>
    apply RepairProcedures.branch_ok ((Route.get 0).correct n _) (fun _ => RepairProcedures.zero_ok _ _)
    intro _ _ eq; cases eq
  | some s =>
    apply RepairProcedures.branch_ok ((Route.get 0).correct n _) (by intro h; cases h)
    intro _ _ _; apply on_ok
    have test : Computes unfinished n (stepContext P s trials) (Data.bit (decide (s.processed≠univ))) := on_ok _ _ (RepairProcedures.unfinished_ok _)
    apply RepairProcedures.if_ok test
    · intro hn; simp only [conclude,if_neg (of_decide_eq_true hn)]; exact RepairProcedures.zero_ok _ _
    · intro hn; have full := Classical.not_not.mp (of_decide_eq_false hn)
      simp only [conclude,if_pos full]; exact (Route.cons (.rest 3) .nil).correct n _

end OptimalSorting.RepairEffects
