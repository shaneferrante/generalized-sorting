import OptimalSorting.RepairAccess

namespace OptimalSorting.RepairProcedures
open GeneralizedSorting GeneralizedSorting.Machine
open RepairStateMachine (mask certs certData)
open EdgeMatrixMachine (matrix)
variable {n : ℕ}

inductive Route where
  | arg | nil
  | get (index : ℕ) | rest (index : ℕ)
  | fst (x : Route) | snd (x : Route)
  | cons (x y : Route)

def Route.data (x : Data) : Route → Data
  | .arg => x | .nil => .nil
  | .get k => (tailValue k x).left | .rest k => tailValue k x
  | .fst r => (r.data x).left | .snd r => (r.data x).right
  | .cons a b => .pair (a.data x) (b.data x)

def Route.proc : Route → Proc
  | .arg => ident | .nil => zero
  | .get k => field k | .rest k => tail k
  | .fst r => seq r.proc left | .snd r => seq r.proc right
  | .cons a b => pair a.proc b.proc

theorem Route.correct (r : Route) (n : ℕ) (x : Data) : Computes r.proc n x (r.data x) := by
  induction r with
  | arg => exact id_ok n x
  | nil => exact zero_ok n x
  | get k => exact field_ok k n x
  | rest k => exact tail_ok k n x
  | fst _ ih => exact seq_ok ih (left_ok _ _)
  | snd _ ih => exact seq_ok ih (right_ok _ _)
  | cons _ _ ih jh => exact pair_ok ih jh

def on (p : Proc) (r : Route) := seq r.proc p

theorem on_ok (p : Proc) (r : Route) {x y : Data} (h : Computes p n (r.data x) y) : Computes (on p r) n x y :=
  seq_ok (r.correct n x) h

def tuple3 (a b c : Route) : Route := .cons a (.cons b c)
def tuple4 (a b c d : Route) : Route := .cons a (tuple3 b c d)
def tuple5 (a b c d e : Route) : Route := .cons a (tuple4 b c d e)

def less : Proc := call (by decide) binaryArgs compareCode 2 (5*.size+7)
theorem less_ok (i j : Fin n) : Computes less n (.pair (Data.unary i.val) (Data.unary j.val)) (Data.bit (decide (i<j))) := by
  apply call_ok _ _ _ _ _ _ _ (by decide)
  intro s hx
  let a := opsRun binaryArgs s ∘ low (r:=4) (by decide)
  obtain ⟨t,c,h,hc,h2,_⟩ := compareCode_exec i.val j.val a (by simp [a,binaryArgs,low,opsRun,Op.apply,hx,Data.left])
    (by simp [a,binaryArgs,low,opsRun,Op.apply,hx,Data.right])
  exact ⟨t,c,h,by change c≤5*n+7; have := i.isLt; omega,h2⟩

def column (Q : Finset (Fin n × Fin n)) (v : Fin n) := Finset.univ.filter fun u => (u,v)∈Q
theorem column_ok (Q : Finset (Fin n × Fin n)) (v : Fin n) :
    Computes (lookup .size) n (.pair (Data.unary v.val) (matrix Q)) (mask (column Q v)) := by
  let data := (directedColumns Q).map (fun bits => Data.list (bits.map Data.bit))
  have hh : (data[v.val]?).getD .nil=mask (column Q v) := by
    simp [data,directedColumns,columnBits,mask,column,remainingBits]
  rw [← hh]
  exact lookup_ok .size v.val data v.isLt.le

theorem cert_ok (s : RepairState n) (u : Fin n) :
    Computes (lookup .size) n (.pair (Data.unary u.val) (certs s)) (certData (s.certificates u)) := by
  let ds := (List.finRange n).map fun v => certData (s.certificates v)
  have hu : u.val<ds.length := by simp [ds]
  simpa [ds,List.getElem?_eq_getElem hu,certs] using lookup_ok (n:=n) .size u.val ds u.isLt.le

theorem remaining_ok (s : RepairState n) (u : Fin n) :
    Computes (lookup .size) n (.pair (Data.unary u.val) (matrix (RepairStateMachine.remains s))) (mask (s.remaining u)) := by
  have eq : column (RepairStateMachine.remains s) u=s.remaining u := by ext; simp [column]
  rw [← eq]; exact column_ok _ _

end OptimalSorting.RepairProcedures
