import OptimalSorting.RepairActionsMachine

namespace OptimalSorting.RepairEffects
open Model GeneralizedSorting Machine
open RepairProcedures (Proc Computes Route on on_ok tuple3 tuple4 tuple5 packed)
open RepairTape (observe)
variable {n : ℕ} {G : Graph n} {α : Type}

def atContext (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u : Fin n) (trials : ℕ) :=
  Data.pair (Data.unary u.val) (.pair (Data.unary n) (.pair (Data.unary trials) (.pair (EdgeMatrixMachine.matrix P.arcs) (packed s))))

def wrap (p : Routine) : Routine := mapped p (Route.cons (.get 0) .nil).proc
theorem wrap_ok {h : Hidden G} {bits : ℕ → Bool} {i : ℕ} {p : QueryProgram (Repair.graph G) α} {enc : α → Data}
    {body : Routine} {x : Data} (he : Implements body h bits i x p enc) : Implements (wrap body) h bits i x (p.map some) (optionData enc) :=
  mapped_ok some he ((Route.cons (.get 0) .nil).correct n _)

inductive Kind where | single | pair
def Kind.Item : Kind → ℕ → Type
  | .single,n => Fin n
  | .pair,n => Fin n × Fin n

def Kind.encode : (k : Kind) → k.Item n → Data
  | .single,v => Data.unary v.val
  | .pair,p => SplitMachine.arcData p
def Kind.action (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u : Fin n) :
    (k : Kind) → k.Item n → QueryProgram (Repair.graph G) (RepairState n)
  | .single,v => repairSingleAction P s u v
  | .pair,e => repairPairAction P s u e.1 e.2

def dispatch (k : Kind) : Routine :=
  let item := Route.fst (.get 0)
  let v := match k with | .single => item | .pair => Route.fst item
  let w := match k with | .single => item | .pair => Route.snd item
  route (.cons (.get 3) (tuple5 (.get 2) v w (.get 5) (.rest 6))) (match k with | .single => singleAction | .pair => pairAction)
def draw (k : Kind) : Routine := bind (route (.cons (.get 0) (.get 3)) sample) (headCase (lift RepairProcedures.zero) (wrap (dispatch k)))

theorem draw_ok (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (u : Fin n) (trials : ℕ) (kind : Kind) (xs : List (kind.Item n))
    (hm : xs.length≤n^2) (hk : trials≤9*(n+1)) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    Implements (draw kind) h bits i (.pair (Data.list (xs.map kind.encode)) (atContext P s u trials))
      (drawAction xs trials (Kind.action P s u kind)) (optionData packed) := by
  let x := Data.pair (Data.list (xs.map kind.encode)) (atContext P s u trials)
  let choose := QueryProgram.fromBits (Repair.graph G) (sampleListProgram xs trials)
  have pick : Implements (route (.cons (.get 0) (.get 3)) sample) h bits i x choose (optionData kind.encode) :=
    route_ok _ (sample_ok h bits i kind.encode xs trials hm hk)
  apply bind_ok pick
  let z := observe h bits choose i
  dsimp only
  generalize zz : (observe h bits choose i).value=choice
  cases choice with
  | none =>
    apply case_exec _ (by intro _ _ eq; cases eq)
    intro _; exact ret_ok (RepairProcedures.zero_ok _ _)
  | some t =>
    apply case_exec (by intro eq; cases eq)
    intro _ _ _; apply wrap_ok
    cases kind with
    | single => exact route_ok _ (single_ok P s u t t h bits z.nextBit)
    | pair => exact route_ok _ (pair_ok P s u t.1 t.2 h bits z.nextBit)

end OptimalSorting.RepairEffects
