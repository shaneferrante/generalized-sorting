import GeneralizedSorting.LinearExtensions
import Mathlib.Tactic

/-! A bounded, executable saturation procedure. No search over paths or orders.
The number of iterations is the public vertex count; machine costs of individual
finite-set operations remain a separate obligation.
-/

namespace GeneralizedSorting

open Finset

def saturate {α : Type*} (f : Finset α → Finset α) : ℕ → Finset α → Finset α
  | 0, S => S
  | k + 1, S => f (saturate f k S)

theorem saturate_subset_succ {α : Type*} (f : Finset α → Finset α)
    (hf : ∀ S, S ⊆ f S) (k : ℕ) (S : Finset α) :
    saturate f k S ⊆ saturate f (k + 1) S := hf _

theorem saturate_card_growth {α : Type*} (f : Finset α → Finset α)
    (hf : ∀ S, S ⊆ f S) (k : ℕ) (S : Finset α)
    (hne : saturate f k S ≠ saturate f (k + 1) S) :
    S.card + k ≤ (saturate f k S).card := by
  induction k with
  | zero => simp [saturate]
  | succ k ih =>
    have hprev : saturate f k S ≠ saturate f (k + 1) S := by
      intro he
      apply hne
      change f (saturate f k S) = f (saturate f (k + 1) S)
      rw [he]
    have hc := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨saturate_subset_succ f hf k S, hprev⟩)
    have hi := ih hprev
    omega

theorem saturate_stable {α : Type*} [Fintype α] (f : Finset α → Finset α)
    (hf : ∀ S, S ⊆ f S) (S : Finset α) :
    f (saturate f (Fintype.card α) S) = saturate f (Fintype.card α) S := by
  by_contra he
  have hne : saturate f (Fintype.card α) S ≠ saturate f (Fintype.card α + 1) S := Ne.symm he
  have hg := saturate_card_growth f hf (Fintype.card α) S hne
  have hc := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨saturate_subset_succ f hf (Fintype.card α) S, hne⟩)
  have hb := card_le_univ (saturate f (Fintype.card α + 1) S)
  omega

def reachStep {N : ℕ} (Q : Finset (Fin N × Fin N)) (A S : Finset (Fin N)) : Finset (Fin N) :=
  S ∪ A.filter (fun v => ∃ u ∈ S, (u, v) ∈ Q)

def reachableSet {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N))
    (u : Fin N) : Finset (Fin N) :=
  saturate (reachStep Q A) N (if u ∈ A then {u} else ∅)

def processedReach {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N))
    (u v : Fin N) : Prop := u ≠ v ∧ v ∈ reachableSet Q A u

instance {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N)) :
    DecidableRel (processedReach Q A) := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ v ∈ reachableSet Q A u))

theorem reachStep_inflationary {N : ℕ} (Q : Finset (Fin N × Fin N)) (A S : Finset (Fin N)) :
    S ⊆ reachStep Q A S := subset_union_left

theorem reachableSet_closed {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N))
    {u v w : Fin N} (hv : v ∈ reachableSet Q A u) (hw : w ∈ A) (hvw : (v, w) ∈ Q) :
    w ∈ reachableSet Q A u := by
  have he := saturate_stable (reachStep Q A) (reachStep_inflationary Q A) (if u ∈ A then {u} else ∅)
  simp only [Fintype.card_fin] at he
  change w ∈ saturate (reachStep Q A) N (if u ∈ A then {u} else ∅)
  rw [← he]
  exact mem_union_right _ (mem_filter.mpr ⟨hw, v, hv, hvw⟩)

theorem reachableSet_induction {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N))
    (u : Fin N) (p : Fin N → Prop) (hstart : u ∈ A → p u)
    (hstep : ∀ v w, p v → w ∈ A → (v, w) ∈ Q → p w)
    {v : Fin N} (hv : v ∈ reachableSet Q A u) : p v := by
  have hall : ∀ k, ∀ v ∈ saturate (reachStep Q A) k (if u ∈ A then {u} else ∅), p v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      by_cases hu : u ∈ A
      · have hvu : v = u := by simpa [saturate, hu] using hv
        subst v
        exact hstart hu
      · simp [saturate, hu] at hv
    | succ k ih =>
      intro v hv
      rcases mem_union.mp hv with hv | hv
      · exact ih v hv
      · obtain ⟨ha, w, hw, hq⟩ := mem_filter.mp hv
        exact hstep w v (ih w hw) ha hq
  exact hall N v hv

theorem reachableSet_subset {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N))
    (u : Fin N) : reachableSet Q A u ⊆ A := by
  intro v hv
  exact reachableSet_induction Q A u (fun w => w ∈ A) (fun hu => hu) (fun _ _ _ hw _ => hw) hv

theorem reachableSet_self {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N))
    {u : Fin N} (hu : u ∈ A) : u ∈ reachableSet Q A u := by
  have hall : ∀ k, u ∈ saturate (reachStep Q A) k {u} := by
    intro k
    induction k with
    | zero => simp [saturate]
    | succ k ih => exact reachStep_inflationary Q A _ ih
  simpa [reachableSet, hu] using hall N

theorem reachableSet_least {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N))
    (u : Fin N) (B : Finset (Fin N)) (hu : u ∈ A → u ∈ B)
    (hclosed : ∀ v ∈ B, ∀ w ∈ A, (v, w) ∈ Q → w ∈ B) : reachableSet Q A u ⊆ B := by
  intro v hv
  exact reachableSet_induction Q A u (fun w => w ∈ B) hu (fun v w hv hw hq => hclosed v hv w hw hq) hv

theorem reachableSet_mono {N : ℕ} {Q R : Finset (Fin N × Fin N)} {A B : Finset (Fin N)}
    (hQ : Q ⊆ R) (hA : A ⊆ B) (u : Fin N) : reachableSet Q A u ⊆ reachableSet R B u := by
  apply reachableSet_least Q A u _
  · intro hu; exact reachableSet_self R B (hA hu)
  · intro v hv w hw hq; exact reachableSet_closed R B hv (hA hw) (hQ hq)

theorem reachableSet_trans {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N))
    {u v w : Fin N} (hv : v ∈ reachableSet Q A u) (hw : w ∈ reachableSet Q A v) :
    w ∈ reachableSet Q A u := by
  exact reachableSet_least Q A v _ (fun _ => hv)
    (fun _ hx _ hy hq => reachableSet_closed Q A hx hy hq) hw

theorem reachableSet_rank_le {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N))
    (rank : Equiv.Perm (Fin N)) (hQ : Compatible Q rank) {u v : Fin N}
    (hv : v ∈ reachableSet Q A u) : rank u ≤ rank v := by
  exact reachableSet_induction Q A u (fun w => rank u ≤ rank w) (fun _ => le_rfl)
    (fun x y hx _ hxy => hx.trans (le_of_lt (hQ (x, y) hxy))) hv

theorem processedReach_sound {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N))
    (rank : Equiv.Perm (Fin N)) (hQ : Compatible Q rank) {u v : Fin N}
    (hv : processedReach Q A u v) : rank u < rank v :=
  lt_of_le_of_ne (reachableSet_rank_le Q A rank hQ hv.2) (fun he => hv.1 (rank.injective he))

end GeneralizedSorting
