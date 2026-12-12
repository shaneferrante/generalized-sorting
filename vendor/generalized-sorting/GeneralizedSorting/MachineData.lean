import Mathlib.Tactic

/-! Explicit first-order data. These values denote immutable pairs; the later
heap refinement must charge allocation/access. No host-language function is a
primitive data operation, and no hidden-order specification is runtime data. -/

namespace GeneralizedSorting.Machine

inductive Data where
  | nil : Data
  | pair : Data → Data → Data
  deriving DecidableEq, Repr

def Data.left : Data → Data
  | .nil => .nil
  | .pair a _ => a

def Data.right : Data → Data
  | .nil => .nil
  | .pair _ b => b

def Data.unary : ℕ → Data
  | 0 => .nil
  | n + 1 => .pair .nil (unary n)

def Data.list (xs : List Data) : Data := xs.foldr Data.pair .nil

def Data.nodes : Data → ℕ
  | .nil => 0
  | .pair a b => 1 + nodes a + nodes b

theorem Data.unary_nodes (n : ℕ) : (Data.unary n).nodes = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unary, nodes, ih, Nat.add_comm]

theorem Data.list_nodes (xs : List Data) : (Data.list xs).nodes = xs.length + (xs.map Data.nodes).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Data.list, nodes, List.foldr] at *; omega

abbrev Store (R : ℕ) := Fin R → Data

/-- Exactly five operations; copying denotes a reference copy in the source
semantics. A concrete heap simulation remains a separate obligation. -/
inductive Op (R : ℕ) where
  | clear : Fin R → Op R
  | copy : Fin R → Fin R → Op R
  | pair : Fin R → Fin R → Fin R → Op R
  | left : Fin R → Fin R → Op R
  | right : Fin R → Fin R → Op R
  deriving DecidableEq, Repr

def Op.apply {R : ℕ} : Op R → Store R → Store R
  | .clear d, s => Function.update s d .nil
  | .copy d a, s => Function.update s d (s a)
  | .pair d a b, s => Function.update s d (.pair (s a) (s b))
  | .left d a, s => Function.update s d (s a).left
  | .right d a, s => Function.update s d (s a).right

inductive Code (R : ℕ) where
  | skip : Code R
  | op : Op R → Code R
  | seq : Code R → Code R → Code R
  | branch : Fin R → Code R → Code R → Code R
  | loop : Fin R → Code R → Code R
  deriving DecidableEq, Repr

/-- Branches test nil versus pair, with no structural equality primitive. -/
structure Config (R : ℕ) where
  pending : List (Code R)
  store : Store R

def step {R : ℕ} : Config R → Option (Config R)
  | ⟨[], _⟩ => none
  | ⟨.skip :: rest, s⟩ => some ⟨rest, s⟩
  | ⟨.op op :: rest, s⟩ => some ⟨rest, op.apply s⟩
  | ⟨.seq a b :: rest, s⟩ => some ⟨a :: b :: rest, s⟩
  | ⟨.branch r a b :: rest, s⟩ =>
      match s r with
      | .nil => some ⟨a :: rest, s⟩
      | .pair _ _ => some ⟨b :: rest, s⟩
  | ⟨.loop r body :: rest, s⟩ =>
      match s r with
      | .nil => some ⟨rest, s⟩
      | .pair _ _ => some ⟨body :: .loop r body :: rest, s⟩

def run {R : ℕ} : ℕ → Config R → Config R
  | 0, s => s
  | fuel + 1, s => match step s with
      | none => s
      | some t => run fuel t

/-- Exact primitive/control step relation. -/
inductive Steps {R : ℕ} : ℕ → Config R → Config R → Prop
  | zero (s) : Steps 0 s s
  | succ {n s t u} : step s = some t → Steps n t u → Steps (n + 1) s u

theorem Steps.trans {R a b : ℕ} {s t u : Config R} (h1 : Steps a s t) (h2 : Steps b t u) :
    Steps (a + b) s u := by
  induction h1 with
  | zero => simpa using h2
  | succ hs ht ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Steps.succ hs (ih h2)

theorem Steps.run {R n : ℕ} {s t : Config R} (h : Steps n s t) : run n s = t := by
  induction h with
  | zero => rfl
  | succ hs ht ih => simpa [Machine.run, hs] using ih

theorem run_finished {R fuel : ℕ} (s : Store R) : run fuel ⟨[], s⟩ = ⟨[], s⟩ := by
  cases fuel <;> rfl

/-- Compositional total execution judgments. Their costs are proved to match
the first-order small-step interpreter; these are not annotations on host code. -/
inductive Exec {R : ℕ} : Code R → Store R → Store R → ℕ → Prop
  | skip (s) : Exec .skip s s 1
  | op (op s) : Exec (.op op) s (op.apply s) 1
  | seq {a b s t u ca cb} : Exec a s t ca → Exec b t u cb → Exec (.seq a b) s u (1 + ca + cb)
  | branch_nil {r a b s t c} : s r = .nil → Exec a s t c → Exec (.branch r a b) s t (1 + c)
  | branch_pair {r a b s t x y c} : s r = .pair x y → Exec b s t c → Exec (.branch r a b) s t (1 + c)
  | loop_nil {r body s} : s r = .nil → Exec (.loop r body) s s 1
  | loop_pair {r body s t u x y cb ct} : s r = .pair x y →
      Exec body s t cb → Exec (.loop r body) t u ct → Exec (.loop r body) s u (1 + cb + ct)

theorem Exec.steps {R : ℕ} {code : Code R} {s t : Store R} {cost : ℕ}
    (h : Exec code s t cost) (rest : List (Code R)) : Steps cost ⟨code :: rest, s⟩ ⟨rest, t⟩ := by
  induction h generalizing rest with
  | skip s => exact Steps.succ rfl (Steps.zero _)
  | op op s => exact Steps.succ rfl (Steps.zero _)
  | seq ha hb iha ihb =>
    have hh := Steps.succ (s := ⟨.seq _ _ :: rest, _⟩) rfl ((iha (_ :: rest)).trans (ihb rest))
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
  | @branch_nil r a b s t c hs h ih =>
    have hh := Steps.succ (s := ⟨.branch r a b :: rest, s⟩) (by simp [step, hs]) (ih rest)
    simpa only [Nat.add_comm] using hh
  | @branch_pair r a b s t x y c hs h ih =>
    have hh := Steps.succ (s := ⟨.branch r a b :: rest, s⟩) (by simp [step, hs]) (ih rest)
    simpa only [Nat.add_comm] using hh
  | loop_nil hs => exact Steps.succ (by simp [step, hs]) (Steps.zero _)
  | @loop_pair r body s t u x y cb ct hs hb ht ihb iht =>
    have hh := Steps.succ (s := ⟨.loop r body :: rest, s⟩) (by simp [step, hs])
      ((ihb (_ :: rest)).trans (iht rest))
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

theorem Exec.run {R : ℕ} {code : Code R} {s t : Store R} {cost : ℕ}
    (h : Exec code s t cost) : run cost ⟨[code], s⟩ = ⟨[], t⟩ := (h.steps []).run

end GeneralizedSorting.Machine
