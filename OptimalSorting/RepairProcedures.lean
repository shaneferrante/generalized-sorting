import GeneralizedSorting.MachineStraightLine
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Compositional register routines for the repair control logic. A routine
takes and returns a single pair-encoded datum in register 0. The private
stack in register 31 is restored on return, including after nested calls. -/
namespace OptimalSorting.RepairProcedures
open GeneralizedSorting.Machine Polynomial

inductive Budget where
  | size
  | const (k : ℕ)
  | add (a b : Budget)
  | mul (a b : Budget)
  | pow (a : Budget) (k : ℕ)
  deriving Repr

instance (k : ℕ) : OfNat Budget k := ⟨.const k⟩
instance : Add Budget := ⟨.add⟩
instance : Mul Budget := ⟨.mul⟩
instance : HPow Budget ℕ Budget := ⟨.pow⟩

def Budget.eval (n : ℕ) : Budget → ℕ
  | .size => n
  | .const k => k
  | .add a b => a.eval n + b.eval n
  | .mul a b => a.eval n * b.eval n
  | .pow a k => (a.eval n)^k

noncomputable def Budget.polynomial : Budget → Polynomial ℕ
  | .size => X
  | .const k => C k
  | .add a b => a.polynomial+b.polynomial
  | .mul a b => a.polynomial*b.polynomial
  | .pow a k => a.polynomial^k

@[simp] theorem Budget.eval_polynomial (b : Budget) (n : ℕ) : b.polynomial.eval n=b.eval n := by
  induction b <;> simp_all [Budget.polynomial,Budget.eval]

@[simp] theorem Budget.run_add (a b : Budget) (n : ℕ) : (a+b).eval n=a.eval n+b.eval n := rfl
@[simp] theorem Budget.run_mul (a b : Budget) (n : ℕ) : (a*b).eval n=a.eval n*b.eval n := rfl
@[simp] theorem Budget.run_nat (k n : ℕ) : (OfNat.ofNat k : Budget).eval n=k := rfl
@[simp] theorem Budget.run_pow (a : Budget) (k n : ℕ) : (a^k).eval n=(a.eval n)^k := rfl
@[simp] theorem Budget.run_size (n : ℕ) : Budget.size.eval n=n := rfl

structure Proc where
  code : Code 32
  budget : Budget

def Computes (p : Proc) (n : ℕ) (x y : Data) : Prop :=
  ∀ s : Store 32, s 0=x → ∃ t c, Exec p.code s t c ∧ c≤p.budget.eval n ∧ t 0=y ∧ t 31=s 31

def ident : Proc := ⟨.skip,1⟩
def zero : Proc := ⟨.op (.clear 0),1⟩
def left : Proc := ⟨.op (.left 0 0),1⟩
def right : Proc := ⟨.op (.right 0 0),1⟩
def seq (p q : Proc) : Proc := ⟨.seq p.code q.code,p.budget+q.budget+1⟩

theorem id_ok (n : ℕ) (x : Data) : Computes ident n x x :=
  fun s h => ⟨s,1,Exec.skip _,by exact Nat.le_refl 1,h,rfl⟩
theorem zero_ok (n : ℕ) (x : Data) : Computes zero n x .nil :=
  fun s _ => ⟨_,1,Exec.op _ _,by exact Nat.le_refl 1,by simp [Op.apply],by simp [Op.apply]⟩
theorem left_ok (n : ℕ) (x : Data) : Computes left n x x.left :=
  fun s h => ⟨_,1,Exec.op _ _,by exact Nat.le_refl 1,by simp [Op.apply,h],by simp [Op.apply]⟩
theorem right_ok (n : ℕ) (x : Data) : Computes right n x x.right :=
  fun s h => ⟨_,1,Exec.op _ _,by exact Nat.le_refl 1,by simp [Op.apply,h],by simp [Op.apply]⟩

variable {n : ℕ} {x a b : Data} {p q : Proc}

theorem seq_ok (hp : Computes p n x a) (hq : Computes q n a b) : Computes (seq p q) n x b := by
  intro s hs
  obtain ⟨u,c,hu,hc,ha,hstack⟩ := hp s hs
  obtain ⟨t,d,ht,hd,hb,hstack'⟩ := hq u ha
  exact ⟨t,_,Exec.seq hu ht,by change 1+c+d≤p.budget.eval n+q.budget.eval n+1; omega,hb,hstack'.trans hstack⟩

def push : Op 32 := .pair 31 0 31
def pop : Op 32 := .right 31 31
def exchange : List (Op 32) := [.left 1 31,.right 31 31,.pair 31 0 31,.copy 0 1]
def collect : List (Op 32) := [.left 1 31,.pair 0 1 0,pop]

def pair (p q : Proc) : Proc := ⟨.seq (.op push) (.seq p.code (.seq (opsCode exchange) (.seq q.code (opsCode collect)))),
  p.budget+q.budget+21⟩

theorem pair_ok (hp : Computes p n x a) (hq : Computes q n x b) : Computes (pair p q) n x (.pair a b) := by
  intro s hs
  let start := push.apply s
  have hstart : Exec (.op push) s start 1 := .op _ _
  obtain ⟨u,c,hu,hc,u0,u31⟩ := hp start (by simpa [start,push,Op.apply] using hs)
  have stk : u 31=Data.pair x (s 31) := u31.trans (by simp [start,push,Op.apply,hs])
  let v := opsRun exchange u
  have ev : Exec (opsCode exchange) u v 9 := opsCode_exec ..
  have v0 : v 0=x := by simp [v,exchange,opsRun,Op.apply,stk,Data.left]
  have v31 : v 31=.pair a (s 31) := by simp [v,exchange,opsRun,Op.apply,stk,u0,Data.right]
  obtain ⟨z,d,hz,hd,z0,z31⟩ := hq v v0
  have sz := z31.trans v31
  let t := opsRun collect z
  have et : Exec (opsCode collect) z t 7 := opsCode_exec ..
  refine ⟨t,_,Exec.seq hstart (Exec.seq hu (Exec.seq ev (Exec.seq hz et))),?_,?_,?_⟩
  · change _≤p.budget.eval n+q.budget.eval n+21; omega
  · simp [t,collect,pop,opsRun,Op.apply,sz,z0,Data.left]
  · simp [t,collect,pop,opsRun,Op.apply,sz,Data.right]

def restore : List (Op 32) := [.left 0 31,pop]
def branch (test yes no : Proc) : Proc := ⟨.seq (.op push) (.seq test.code
    (.branch 0 (.seq (opsCode restore) no.code) (.seq (opsCode restore) yes.code))),
  test.budget+yes.budget+no.budget+10⟩

theorem branch_ok {d y : Data} {test yes no : Proc} (ht : Computes test n x d)
    (hf : d=.nil → Computes no n x y) (hp : ∀ a b, d=.pair a b → Computes yes n x y) :
    Computes (branch test yes no) n x y := by
  intro s hs
  let start := push.apply s
  have hstart : Exec (.op push) s start 1 := .op _ _
  obtain ⟨u,k,hu,hk,u0,u31⟩ := ht start (by simpa [start,push,Op.apply] using hs)
  have stk : u 31=Data.pair x (s 31) := u31.trans (by simp [start,push,Op.apply,hs])
  let v := opsRun restore u
  have ev : Exec (opsCode restore) u v 5 := opsCode_exec ..
  have v0 : v 0=x := by simp [v,restore,pop,opsRun,Op.apply,stk,Data.left]
  have v31 : v 31=s 31 := by simp [v,restore,pop,opsRun,Op.apply,stk,Data.right]
  cases d with
  | nil =>
    obtain ⟨t,c,he,hc,h0,h31⟩ := hf rfl v v0
    exact ⟨t,_,Exec.seq hstart (Exec.seq hu (Exec.branch_nil u0 (Exec.seq ev he))),by change _≤test.budget.eval n+yes.budget.eval n+no.budget.eval n+10; omega,h0,h31.trans v31⟩
  | pair a b =>
    obtain ⟨t,c,he,hc,h0,h31⟩ := hp a b rfl v v0
    exact ⟨t,_,Exec.seq hstart (Exec.seq hu (Exec.branch_pair u0 (Exec.seq ev he))),by change _≤test.budget.eval n+yes.budget.eval n+no.budget.eval n+10; omega,h0,h31.trans v31⟩

/-- Iterate downward over 0 through k-1. Each invocation receives the current
index, accumulator, and environment. The environment may contain shared lists. -/
def iteration : List (Op 32) := [.right 1 1,.pair 31 2 31,.pair 31 1 31,.pair 0 0 2,.pair 0 1 0]
def restoreLoop : List (Op 32) := [.left 1 31,pop,.left 2 31,pop]
def unpack : List (Op 32) := [.left 1 0,.right 0 0,.right 2 0,.left 0 0]
def body (f : Proc) : Code 32 := .seq (opsCode iteration) (.seq f.code (opsCode restoreLoop))
def descend (f : Proc) (count : Budget) : Proc := ⟨.seq (opsCode unpack) (.loop 1 (body f)),
  count*(f.budget+23)+11⟩

def foldDown (step : ℕ → Data → Data) : ℕ → Data → Data
  | 0,z => z
  | k+1,z => foldDown step k (step k z)

theorem loop_ok (f : Proc) (env : Data) (step : ℕ → Data → Data) (k : ℕ) (z : Data)
    (P : ℕ → Data → Prop) (valid : P k z)
    (hs : ∀ j y, P (j+1) y → Computes f n (.pair (Data.unary j) (.pair y env)) (step j y) ∧ P j (step j y))
    (s : Store 32) (s0 : s 0=z) (s1 : s 1=Data.unary k) (s2 : s 2=env) :
    ∃ t c, Exec (.loop 1 (body f)) s t c ∧ c≤k*(f.budget.eval n+23)+1 ∧ t 0=foldDown step k z ∧ t 31=s 31 := by
  induction k generalizing z s with
  | zero => exact ⟨s,1,Exec.loop_nil s1,by simp,s0,rfl⟩
  | succ k ih =>
    let a := opsRun iteration s
    have ha : Exec (opsCode iteration) s a 11 := opsCode_exec ..
    have a0 : a 0=.pair (Data.unary k) (.pair z env) := by simp [a,iteration,opsRun,Op.apply,s0,s1,s2,Data.unary,Data.right]
    have a31 : a 31=.pair (Data.unary k) (.pair env (s 31)) := by simp [a,iteration,opsRun,Op.apply,s1,s2,Data.unary,Data.right]
    obtain ⟨run,hv⟩ := hs k z valid
    obtain ⟨u,c,hu,hc,u0,u31⟩ := run a a0
    have stk := u31.trans a31
    let b := opsRun restoreLoop u
    have hb : Exec (opsCode restoreLoop) u b 9 := opsCode_exec ..
    have b0 : b 0=step k z := by simpa [b,restoreLoop,pop,opsRun,Op.apply] using u0
    have b1 : b 1=Data.unary k := by simp [b,restoreLoop,pop,opsRun,Op.apply,stk,Data.left]
    have b2 : b 2=env := by simp [b,restoreLoop,pop,opsRun,Op.apply,stk,Data.left,Data.right]
    have b31 : b 31=s 31 := by simp [b,restoreLoop,pop,opsRun,Op.apply,stk,Data.right]
    obtain ⟨t,d,ht,hd,t0,t31⟩ := ih _ hv b b0 b1 b2
    exact ⟨t,_,Exec.loop_pair s1 (Exec.seq ha (Exec.seq hu hb)) ht,by rw [Nat.succ_mul]; omega,t0,t31.trans b31⟩

theorem descend_ok (f : Proc) (count : Budget) (env : Data) (step : ℕ → Data → Data) (k : ℕ) (z : Data)
    (hk : k≤count.eval n) (P : ℕ → Data → Prop) (valid : P k z)
    (hs : ∀ j y, P (j+1) y → Computes f n (.pair (Data.unary j) (.pair y env)) (step j y) ∧ P j (step j y)) :
    Computes (descend f count) n (.pair (Data.unary k) (.pair z env)) (foldDown step k z) := by
  intro s h
  let a := opsRun unpack s
  have ha : Exec (opsCode unpack) s a 9 := opsCode_exec ..
  obtain ⟨t,c,ht,hc,t0,t31⟩ := loop_ok f env step k z P valid hs a (by simp [a,unpack,opsRun,Op.apply,h,Data.left,Data.right])
    (by simp [a,unpack,opsRun,Op.apply,h,Data.left]) (by simp [a,unpack,opsRun,Op.apply,h,Data.right])
  exact ⟨t,_,Exec.seq ha ht,by change _≤count.eval n*(f.budget.eval n+23)+11; have := Nat.mul_le_mul_right (f.budget.eval n+23) hk; omega,
    t0,t31.trans (by simp [a,unpack,opsRun,Op.apply])⟩

end OptimalSorting.RepairProcedures
