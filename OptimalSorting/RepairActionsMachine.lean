import OptimalSorting.RepairProbeMachine

namespace OptimalSorting.RepairEffects
open Model GeneralizedSorting Machine
open RepairProcedures (Proc Computes Route on on_ok tuple3 tuple4 packed)
open RepairTape (observe)
variable {n : ℕ} {G : Graph n}

def actionContext (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u v w : Fin n) :=
  Data.pair (Data.unary n) (.pair (Data.unary u.val) (.pair (Data.unary v.val) (.pair (Data.unary w.val) (.pair (EdgeMatrixMachine.matrix P.arcs) (packed s)))))

def firstProbe := route (tuple4 (.get 1) (.get 2) (.get 4) (.rest 5)) probe
def secondProbe := route (tuple4 (.get 2) (.get 4) (.get 5) (.snd (.get 0))) probe
def oldState := Route.snd (.get 0)
def firstBit := Route.fst (.get 0)
def singleStore := on RepairProcedures.storeCert (tuple3 (.get 2) (.cons .nil (.get 3)) oldState)
def singleAction := mapped firstProbe (RepairProcedures.branch firstBit.proc singleStore oldState.proc)
def maxAccept := on RepairProcedures.accept (tuple3 (.get 1) (.get 2) oldState)
def maximumAction := mapped firstProbe (RepairProcedures.branch firstBit.proc maxAccept oldState.proc)
def bothBits := RepairProcedures.conjunction firstBit.proc (Route.fst (.get 1)).proc
def pairStore := on RepairProcedures.storeCert (tuple3 (.get 3) (.cons (.cons .nil .nil) (.cons (.get 4) (.get 5))) oldState)
def pairAction := bind firstProbe (mapped secondProbe (RepairProcedures.branch bothBits pairStore oldState.proc))

theorem first_ok (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u v w : Fin n) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    Implements firstProbe h bits i (actionContext P s u v w) (repairProbe P s u v) answerState := route_ok _ (probe_ok P s u v h bits i)

theorem single_ok (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u v w : Fin n) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    Implements singleAction h bits i (actionContext P s u v w) (repairSingleAction P s u v) packed := by
  apply mapped_ok _ (first_ok P s u v w h bits i)
  let z := (observe h bits (repairProbe P s u v) i).value
  let x := Data.pair (answerState z) (actionContext P s u v w)
  change Computes _ n x (packed (if z.2 then repairStore z.1 u (.single v) else z.1))
  apply RepairProcedures.if_ok (firstBit.correct n x)
  · intro hz; rw [if_pos hz]; exact on_ok _ _ (RepairProcedures.store_ok z.1 u (.single v))
  · intro hz; simp only [hz,Bool.false_eq_true,if_false]; exact oldState.correct n x

theorem maximum_ok (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u v w : Fin n) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    Implements maximumAction h bits i (actionContext P s u v w) (repairMaximumAction P s u v) packed := by
  apply mapped_ok _ (first_ok P s u v w h bits i)
  let z := (observe h bits (repairProbe P s u v) i).value
  let x := Data.pair (answerState z) (actionContext P s u v w)
  change Computes _ n x (packed (if z.2 then repairAccept z.1 u else z.1))
  apply RepairProcedures.if_ok (firstBit.correct n x)
  · intro hz; rw [if_pos hz]; exact on_ok _ _ (RepairProcedures.accept_ok z.1 u)
  · intro hz; simp only [hz,Bool.false_eq_true,if_false]; exact oldState.correct n x

theorem pair_ok (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u v w : Fin n) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    Implements pairAction h bits i (actionContext P s u v w) (repairPairAction P s u v w) packed := by
  apply bind_ok (first_ok P s u v w h bits i)
  let a := observe h bits (repairProbe P s u v) i
  let env := Data.pair (answerState a.value) (actionContext P s u v w)
  have second : Implements secondProbe h bits a.nextBit env (repairProbe P a.value.1 u w) answerState :=
    route_ok _ (probe_ok P a.value.1 u w h bits a.nextBit)
  apply mapped_ok _ second
  let b := (observe h bits (repairProbe P a.value.1 u w) a.nextBit).value
  let x := Data.pair (answerState b) env
  change Computes _ n x (packed (if a.value.2 && b.2 then repairStore b.1 u (.pair v w) else b.1))
  have test : Computes bothBits n x (Data.bit (a.value.2 && b.2)) := by
    rw [Bool.and_comm a.value.2 b.2]
    exact RepairProcedures.and_ok (firstBit.correct n x) (fun _ => (Route.fst (.get 1)).correct n x)
  apply RepairProcedures.if_ok test
  · intro hy; rw [if_pos hy]; exact on_ok _ _ (RepairProcedures.store_ok b.1 u (.pair v w))
  · intro hn; rw [if_neg (by simpa using hn)]; exact oldState.correct n x

end OptimalSorting.RepairEffects
