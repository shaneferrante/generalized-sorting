import GeneralizedSorting.Model
import Mathlib.Data.Fintype.Perm
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Public compatible-order states and a lazy weighted adjacent-swap chain.
This file proves preservation and uniform stationarity, not mixing or a
polynomial-time sampling guarantee. The latter remain separate obligations.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

/-- A rank permutation compatible with all publicly known arcs. -/
def Compatible {N : ℕ} (Q : Finset (Fin N × Fin N)) (rank : Equiv.Perm (Fin N)) : Prop :=
  ∀ e ∈ Q, rank e.1 < rank e.2

instance {N : ℕ} (Q : Finset (Fin N × Fin N)) (rank : Equiv.Perm (Fin N)) :
    Decidable (Compatible Q rank) := inferInstanceAs (Decidable (∀ e ∈ Q, rank e.1 < rank e.2))

abbrev Extension {N : ℕ} (Q : Finset (Fin N × Fin N)) :=
  {rank : Equiv.Perm (Fin N) // Compatible Q rank}

/-- Specification only: truthful known arcs guarantee existence of a state.
The sampler itself never receives the hidden order. -/
theorem extension_nonempty_of_truth {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (Q : Finset (Fin N × Fin N)) (hQ : ∀ e ∈ Q, h.Before e.1 e.2) :
    Nonempty (Extension Q) := ⟨⟨h.rank, hQ⟩⟩

/-- Restrict any involution by rejecting moves that leave the valid subset. -/
def restrictedMove {α : Type*} (p : α → Prop) [DecidablePred p]
    (f : α → α) (x : {a // p a}) : {a // p a} :=
  if h : p (f x.val) then ⟨f x.val, h⟩ else x

theorem restrictedMove_involutive {α : Type*} (p : α → Prop) [DecidablePred p]
    (f : α → α) (hf : Function.Involutive f) :
    Function.Involutive (restrictedMove p f) := by
  intro x
  by_cases hx : p (f x.val)
  · have hback : p (f (f x.val)) := by rw [hf]; exact x.property
    apply Subtype.ext
    simpa [restrictedMove, hx, hback] using hf x.val
  · simp [restrictedMove, hx]

/-- Adjacent rank positions; k ranges from zero to N-2. -/
def adjacentRankSwap {N : ℕ} (k : Fin (N - 1)) (rank : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin N) :=
  rank.trans (Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩)

theorem adjacentRankSwap_involutive {N : ℕ} (k : Fin (N - 1)) :
    Function.Involutive (adjacentRankSwap k) := by
  intro rank
  ext v
  simp [adjacentRankSwap]

def adjacentMove {N : ℕ} (Q : Finset (Fin N × Fin N)) (k : Fin (N - 1)) :
    Extension Q → Extension Q := restrictedMove (Compatible Q) (adjacentRankSwap k)

theorem adjacentMove_involutive {N : ℕ} (Q : Finset (Fin N × Fin N)) (k : Fin (N - 1)) :
    Function.Involutive (adjacentMove Q k) :=
  restrictedMove_involutive _ _ (adjacentRankSwap_involutive k)

/-- There are i(N-i) labels for boundary i, and two equally weighted coin
values. The label representation avoids real-valued weights in execution. -/
abbrev ExtensionChoice (N : ℕ) :=
  (Σ k : Fin (N - 1), Fin ((k.val + 1) * (N - (k.val + 1)))) × Bool

def extensionChoiceDefault (N : ℕ) (hn : 2 ≤ N) : ExtensionChoice N :=
  (⟨⟨0, by omega⟩, ⟨0, by simp; omega⟩⟩, false)

def extensionStep {N : ℕ} (Q : Finset (Fin N × Fin N)) (c : ExtensionChoice N)
    (x : Extension Q) : Extension Q :=
  if c.2 then adjacentMove Q c.1.1 x else x

theorem extensionStep_involutive {N : ℕ} (Q : Finset (Fin N × Fin N)) (c : ExtensionChoice N) :
    Function.Involutive (extensionStep Q c) := by
  intro x
  cases hc : c.2
  · simp [extensionStep, hc]
  · simpa [extensionStep, hc] using adjacentMove_involutive Q c.1.1 x

/-- A finite permutation preserves the uniform probability mass function. -/
theorem uniform_map_perm {α : Type*} [Fintype α] [Nonempty α] (e : Equiv.Perm α) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype α := by
  classical
  ext b
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply]
  have heq : ∀ a, b = e a ↔ a = e.symm b := fun a => by
    constructor
    · intro h
      exact (e.symm_apply_eq.mpr h).symm
    · intro h
      simp [h]
  simp_rw [heq]
  simp

noncomputable def extensionKernel {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (x : Extension Q) : PMF (Extension Q) :=
  (PMF.uniformOfFintype (ExtensionChoice N)).map (fun c => extensionStep Q c x)

/-- Each fixed proposal is a permutation, so the randomized chain preserves
the uniform distribution. This does not assert convergence to that distribution. -/
theorem extensionKernel_stationary {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] [Nonempty (Extension Q)] :
    (PMF.uniformOfFintype (Extension Q)).bind (extensionKernel Q) =
      PMF.uniformOfFintype (Extension Q) := by
  change (PMF.uniformOfFintype (Extension Q)).bind
    (fun x => (PMF.uniformOfFintype (ExtensionChoice N)).bind
      (fun c => PMF.pure (extensionStep Q c x))) = _
  rw [PMF.bind_comm]
  have hfixed : ∀ c : ExtensionChoice N,
      (PMF.uniformOfFintype (Extension Q)).bind (fun x => PMF.pure (extensionStep Q c x)) =
        PMF.uniformOfFintype (Extension Q) := by
    intro c
    exact uniform_map_perm ((extensionStep_involutive Q c).toPerm (extensionStep Q c))
  simp_rw [hfixed]
  exact PMF.bind_const _ _

end GeneralizedSorting
