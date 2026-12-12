import OptimalSorting.RepairRouting
import OptimalSorting.RepairObservation

namespace OptimalSorting.RepairEffects
open Model GeneralizedSorting Machine QueryRAM
open RepairProcedures (Proc Budget Computes Route)
open RepairTape (observe)
variable {n : ℕ} {G : Graph n} {α β : Type}

structure Routine where
  code : Block 32
  budget : Budget

def Executes (p : Routine) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (input value : Data) (j q : ℕ) : Prop :=
  ∀ (s : Store 32) (asks : ℕ), s 0=input → ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits)
    0 1 13 p.code s i asks t j (asks+q) c ∧ c≤p.budget.eval n ∧ t 0=value ∧ t 31=s 31

def Implements (p : Routine) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (input : Data) (program : QueryProgram (Repair.graph G) α) (enc : α → Data) :=
  let z := observe h bits program i
  Executes p h bits i input (enc z.value) z.nextBit z.queries

def lift (p : Proc) : Routine := ⟨.base (.pure p.code),p.budget⟩
def seq (a b : Routine) : Routine := ⟨.seq a.code b.code,a.budget+b.budget+1⟩

variable {h : Hidden G} {bits : ℕ → Bool} {i j k qa qb : ℕ} {x y z : Data}

theorem lift_ok {p : Proc} (hp : Computes p n x y) : Executes (lift p) h bits i x y i 0 := by
  intro s asks hs; obtain ⟨t,c,he,hc,ho,h31⟩ := hp s hs
  exact ⟨t,c,.base (.pure he i),hc,ho,h31⟩

theorem seq_ok {a b : Routine} (ha : Executes a h bits i x y j qa) (hb : Executes b h bits j y z k qb) :
    Executes (seq a b) h bits i x z k (qa+qb) := by
  intro s asks hs
  obtain ⟨u,c,hu,hc,u0,u31⟩ := ha s asks hs
  obtain ⟨t,d,ht,hd,t0,t31⟩ := hb u (asks+qa) u0
  exact ⟨t,_,(Nat.add_assoc asks qa qb) ▸ BlockExec.seq hu ht,by change 1+c+d≤a.budget.eval n+b.budget.eval n+1; omega,t0,t31.trans u31⟩

def install : List (Op 32) := [.left 1 31,RepairProcedures.pop,.pair 0 0 1]
def bind (a b : Routine) : Routine := ⟨.seq (.base (.pure (.op RepairProcedures.push))) (.seq a.code (.seq (.base (.pure (opsCode install))) b.code)),
  a.budget+b.budget+11⟩

theorem bind_exec {a b : Routine} (ha : Executes a h bits i x y j qa) (hb : Executes b h bits j (.pair y x) z k qb) :
    Executes (bind a b) h bits i x z k (qa+qb) := by
  intro s asks hs
  let start := RepairProcedures.push.apply s
  have hstart : Exec (.op RepairProcedures.push) s start 1 := .op _ _
  obtain ⟨u,c,hu,hc,u0,u31⟩ := ha start asks (by simpa [start,RepairProcedures.push,Op.apply] using hs)
  have stk : u 31=Data.pair x (s 31) := u31.trans (by simp [start,RepairProcedures.push,Op.apply,hs])
  let v := opsRun install u
  have hv : Exec (opsCode install) u v 7 := opsCode_exec ..
  have v0 : v 0=.pair y x := by simp [v,install,RepairProcedures.pop,opsRun,Op.apply,stk,u0,Data.left]
  have v31 : v 31=s 31 := by simp [v,install,RepairProcedures.pop,opsRun,Op.apply,stk,Data.right]
  obtain ⟨t,d,ht,hd,t0,t31⟩ := hb v (asks+qa) v0
  have run := BlockExec.seq (.base (.pure hstart i)) (BlockExec.seq hu (BlockExec.seq (.base (.pure hv j)) ht))
  exact ⟨t,_,(Nat.add_assoc asks qa qb) ▸ run,by change _≤a.budget.eval n+b.budget.eval n+11; omega,t0,t31.trans v31⟩

theorem bind_ok {a b : Routine} {p : QueryProgram (Repair.graph G) α} {f : α → QueryProgram (Repair.graph G) β}
    {enc : α → Data} {out : β → Data} (ha : Implements a h bits i x p enc)
    (hb : let z := observe h bits p i; Implements b h bits z.nextBit (.pair (enc z.value) x) (f z.value) out) :
    Implements (bind a b) h bits i x (p.bind f) out := by
  unfold Implements; rw [RepairTape.observe_bind]; exact bind_exec ha hb

def before (p : Proc) (b : Routine) := seq (lift p) b
theorem before_ok {a : Proc} {b : Routine} (ha : Computes a n x y) {p : QueryProgram (Repair.graph G) α} {enc : α → Data}
    (hb : Implements b h bits i y p enc) : Implements (before a b) h bits i x p enc := by
  unfold Implements before; simpa only [Nat.zero_add] using seq_ok (lift_ok ha) hb

def route (r : Route) (b : Routine) := before r.proc b
theorem route_ok (r : Route) {b : Routine} {p : QueryProgram (Repair.graph G) α} {enc : α → Data}
    (hb : Implements b h bits i (r.data x) p enc) : Implements (route r b) h bits i x p enc :=
  before_ok (r.correct n x) hb

/-- Test the leading datum while retaining it as an argument to the branch. -/
def headCase (no yes : Routine) : Routine := ⟨.seq (.base (.pure (.op (.left 30 0)))) (.branch 30 no.code yes.code),
  no.budget+yes.budget+3⟩

theorem case_exec {d : Data} {no yes : Routine} (hn : d=.nil → Executes no h bits i (.pair d x) y j qa)
    (hy : ∀ a b, d=.pair a b → Executes yes h bits i (.pair d x) y j qa) : Executes (headCase no yes) h bits i (.pair d x) y j qa := by
  intro s asks hs
  let a := (Op.left (30:Fin 32) 0).apply s
  have ha : Exec (.op (.left 30 0)) s a 1 := .op _ _
  have a30 : a 30=d := by simp [a,Op.apply,hs,Data.left]
  cases d with
  | nil =>
    obtain ⟨t,c,ht,hc,t0,t31⟩ := hn rfl a asks hs
    exact ⟨t,_,BlockExec.seq (.base (.pure ha i)) (BlockExec.branch_nil a30 ht),by change _≤no.budget.eval n+yes.budget.eval n+3; omega,t0,t31⟩
  | pair v w =>
    obtain ⟨t,c,ht,hc,t0,t31⟩ := hy v w rfl a asks hs
    exact ⟨t,_,BlockExec.seq (.base (.pure ha i)) (BlockExec.branch_pair a30 ht),by change _≤no.budget.eval n+yes.budget.eval n+3; omega,t0,t31⟩

def decideWith (test : Proc) (no yes : Routine) := bind (lift test) (headCase no yes)
theorem decide_ok {test : Proc} {no yes : Routine} {d : Data} {p : QueryProgram (Repair.graph G) α} {enc : α → Data}
    (ht : Computes test n x d) (hn : d=.nil → Implements no h bits i (.pair d x) p enc)
    (hy : ∀ a b, d=.pair a b → Implements yes h bits i (.pair d x) p enc) :
    Implements (decideWith test no yes) h bits i x p enc := by
  unfold Implements decideWith; simpa only [Nat.zero_add] using bind_exec (lift_ok ht) (case_exec hn hy)

theorem ret_ok {p : Proc} {a : α} {enc : α → Data} (hp : Computes p n x (enc a)) : Implements (lift p) h bits i x (.ret a) enc :=
  lift_ok hp

def mapped (a : Routine) (post : Proc) := bind a (lift post)
theorem mapped_ok {a : Routine} {post : Proc} {p : QueryProgram (Repair.graph G) α} {enc : α → Data} {out : β → Data}
    (f : α → β) (ha : Implements a h bits i x p enc)
    (hp : let z := observe h bits p i; Computes post n (.pair (enc z.value) x) (out (f z.value))) :
    Implements (mapped a post) h bits i x (p.map f) out := bind_ok ha (ret_ok hp)

end OptimalSorting.RepairEffects
