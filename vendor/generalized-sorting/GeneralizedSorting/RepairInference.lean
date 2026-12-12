import GeneralizedSorting.RepairCertificates
import GeneralizedSorting.InitialExtension
import Mathlib.Order.WellFounded

/-! Sound one-query certification of an ordered incoming row and uniqueness
of the final topological order under the Hamiltonian-path promise.
-/

namespace GeneralizedSorting

open Finset

def repairMaximum {N : ℕ} (Q : Finset (Fin N × Fin N)) (A T : Finset (Fin N)) : Option (Fin N) :=
  (List.finRange N).find? (fun t => decide (t ∈ T ∧ ∀ x ∈ T, x = t ∨ processedReach Q A x t))

theorem repairMaximum_spec {N : ℕ} (Q : Finset (Fin N × Fin N)) (A T : Finset (Fin N))
    {t : Fin N} (ht : repairMaximum Q A T = some t) :
    t ∈ T ∧ ∀ x ∈ T, x = t ∨ processedReach Q A x t := by
  have hp := List.find?_some ht
  exact of_decide_eq_true hp

theorem repairMaximum_exists {N : ℕ} (Q : Finset (Fin N × Fin N)) (A T : Finset (Fin N))
    (rank : Equiv.Perm (Fin N)) (hQ : Compatible Q rank) (hT : T.Nonempty)
    (hchain : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → processedReach Q A x y ∨ processedReach Q A y x) :
    ∃ t, repairMaximum Q A T = some t := by
  obtain ⟨t, ht, hmax⟩ := T.exists_max_image rank hT
  have hgood : t ∈ T ∧ ∀ x ∈ T, x = t ∨ processedReach Q A x t := by
    refine ⟨ht, ?_⟩
    intro x hx
    by_cases he : x = t
    · exact Or.inl he
    · right
      rcases hchain x hx t ht he with hxt | htx
      · exact hxt
      · exact False.elim ((not_lt_of_ge (hmax x hx)) (processedReach_sound Q A rank hQ htx))
  cases hc : repairMaximum Q A T with
  | some t => exact ⟨t, rfl⟩
  | none =>
    have hn := List.find?_eq_none.mp hc t (List.mem_finRange t)
    exact False.elim (hn (decide_eq_true hgood))

theorem repairMaximum_certifies {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (Q : Finset (Fin N × Fin N)) (A T : Finset (Fin N)) (hQ : Compatible Q h.rank)
    {t u : Fin N} (ht : repairMaximum Q A T = some t) (htu : h.Before t u) :
    ∀ x ∈ T, h.Before x u := by
  intro x hx
  rcases (repairMaximum_spec Q A T ht).2 x hx with he | he
  · simpa [he] using htu
  · exact lt_trans (processedReach_sound Q A h.rank hQ he) htu

theorem complete_order_unique {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (Q : Finset (Fin N × Fin N)) (hq : InducedComplete h univ Q)
    (rank : Equiv.Perm (Fin N)) (hr : Compatible Q rank) : rank = h.rank := by
  have hs : StrictMono (fun i => rank (h.rank.symm i)) := by
    intro i j hij
    have hne : h.rank.symm i ≠ h.rank.symm j := fun he => (ne_of_lt hij) (h.rank.symm.injective he)
    apply processedReach_sound Q univ rank hr
    refine ⟨hne, reachableSet_interval h univ Q hq ?_ (fun _ _ _ => mem_univ _)⟩
    simpa using le_of_lt hij
  apply Equiv.ext
  intro u
  have he := le_antisymm (hs.le_id (h.rank u)) (hs.id_le (h.rank u))
  simpa using he

theorem repair_final_rank {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (Q : Finset (Fin N × Fin N)) (hQ : Compatible Q h.rank)
    (hq : InducedComplete h univ Q) : initialRank Q ⟨⟨h.rank, hQ⟩⟩ = h.rank :=
  complete_order_unique h Q hq _ (initialExtension Q ⟨⟨h.rank, hQ⟩⟩).property

end GeneralizedSorting
