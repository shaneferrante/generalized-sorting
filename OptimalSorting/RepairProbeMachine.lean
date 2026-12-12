import OptimalSorting.RepairIO
import OptimalSorting.RepairUpdates

namespace OptimalSorting.RepairEffects
open Model GeneralizedSorting Machine
open RepairProcedures (Proc Computes Route on on_ok tuple3 tuple4 packed)
open EdgeMatrixMachine (matrix)
open RepairTape (observe)
variable {n : ℕ} {G : Graph n} {α : Type}

theorem boolCase {h : Hidden G} {bits : ℕ → Bool} {i : ℕ} {x : Data} {test : Proc} {no yes : Routine}
    {b : Bool} {p : QueryProgram (Repair.graph G) α} {enc : α → Data}
    (ht : Computes test n x (Data.bit b))
    (hf : b=false → Implements no h bits i (.pair (Data.bit false) x) p enc)
    (hs : b=true → Implements yes h bits i (.pair (Data.bit true) x) p enc) :
    Implements (decideWith test no yes) h bits i x p enc := by
  cases b with
  | false => exact decide_ok ht (fun _ => hf rfl) (by intro _ _ eq; cases eq)
  | true => exact decide_ok ht (by intro eq; cases eq) (fun _ _ _ => hs rfl)

def arcTest := RepairProcedures.bind (on (RepairProcedures.lookup .size) (.cons (.get 0) (.rest 2)))
  (on (RepairProcedures.lookup .size) (.cons (.get 2) (.get 0)))

theorem arcTest_ok (v u : Fin n) (Q : Finset (Arc n)) : Computes arcTest n (.pair (Data.unary u.val) (.pair (Data.unary v.val) (matrix Q)))
    (Data.bit (decide ((v,u)∈Q))) := by
  apply RepairProcedures.bind_ok (on_ok _ _ (RepairProcedures.column_ok Q u))
  apply on_ok
  simpa only [RepairProcedures.column,Finset.mem_filter,Finset.mem_univ,true_and] using RepairProcedures.mask_ok (RepairProcedures.column Q u) v

def answerState (a : RepairState n × Bool) := Data.pair (Data.bit a.2) (packed a.1)
def probeContext (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u v : Fin n) :=
  Data.pair (Data.unary u.val) (.pair (Data.unary v.val) (.pair (matrix P.arcs) (packed s)))

def afterProbe : Proc :=
  let uv := tuple3 (.get 2) (.get 3) (.rest 5)
  RepairProcedures.pair (Route.get 0).proc (RepairProcedures.branch (Route.get 0).proc (on RepairProcedures.agree uv) (on RepairProcedures.reject uv))
def probe : Routine :=
  decideWith (on arcTest (tuple3 (.get 0) (.get 1) (.get 2))) (lift (Route.cons .nil (.rest 4)).proc)
    (mapped (route (.cons (.get 2) (.get 1)) ask) afterProbe)

theorem probe_ok (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u v : Fin n) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    Implements probe h bits i (probeContext P s u v) (repairProbe P s u v) answerState := by
  let x := probeContext P s u v
  have test : Computes (on arcTest (tuple3 (.get 0) (.get 1) (.get 2))) n x (Data.bit (decide ((v,u)∈P.arcs))) := on_ok _ _ (arcTest_ok v u P.arcs)
  apply boolCase test
  · intro hn; rw [repairProbe,dif_neg (of_decide_eq_false hn)]
    exact ret_ok ((Route.cons .nil (.rest 4)).correct n _)
  · intro hp
    let q : Query (Repair.graph G) := ⟨v,u,P.legal (of_decide_eq_true hp)⟩
    rw [repairProbe,dif_pos (of_decide_eq_true hp)]
    let f := fun b : Bool => (if b then repairAgree s u v else repairReject s u v,b)
    change Implements _ _ _ _ _ ((QueryProgram.ask q QueryProgram.ret).map f) _
    apply mapped_ok f (route_ok _ (ask_ok h bits i q))
    let b := q.answer (Repair.hidden h)
    let d := Data.pair (Data.bit b) (.pair (Data.bit true) x)
    change Computes afterProbe n d (Data.pair (Data.bit b) (packed (if b then repairAgree s u v else repairReject s u v)))
    apply RepairProcedures.pair_ok ((Route.get 0).correct n d)
    apply RepairProcedures.if_ok ((Route.get 0).correct n d)
    · intro hb; rw [if_pos hb]; exact on_ok _ _ (RepairProcedures.agree_ok s u v)
    · intro hb; simp only [hb,Bool.false_eq_true,if_false]; exact on_ok _ _ (RepairProcedures.reject_ok s u v)

end OptimalSorting.RepairEffects
