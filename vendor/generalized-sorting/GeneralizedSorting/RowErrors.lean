import GeneralizedSorting.FrozenTest

/-! Fixed-domain Hamming counts for reference rows and reconciliation.
All thresholds are natural-number inequalities; empty rows need no exception
in the counting statements.
-/

namespace GeneralizedSorting

open Finset

def disagreements {α : Type*} (S : Finset α) (f g : α → Bool) : Finset α :=
  S.filter (fun a => f a ≠ g a)

theorem disagreements_subset {α : Type*} (S : Finset α) (f g : α → Bool) :
    disagreements S f g ⊆ S := filter_subset _ _

theorem disagreements_triangle {α : Type*} [DecidableEq α]
    (S : Finset α) (f g h : α → Bool) :
    (disagreements S f h).card ≤ (disagreements S f g).card + (disagreements S g h).card := by
  apply (card_le_card (show disagreements S f h ⊆ disagreements S f g ∪ disagreements S g h from ?_)).trans
    (card_union_le _ _)
  intro a ha
  obtain ⟨haS, hne⟩ := mem_filter.mp ha
  by_cases hfg : f a = g a
  · exact mem_union_right _ (mem_filter.mpr ⟨haS, by simpa [hfg] using hne⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨haS, hfg⟩)

theorem disagreement_error_cover {α : Type*} [DecidableEq α]
    (S : Finset α) (prediction reference truth : α → Bool) :
    (disagreements S prediction reference).card ≤
      (disagreements (disagreements S prediction reference) prediction truth).card +
        (disagreements S reference truth).card := by
  apply (card_le_card (show disagreements S prediction reference ⊆
    disagreements (disagreements S prediction reference) prediction truth ∪
      disagreements S reference truth from ?_)).trans (card_union_le _ _)
  intro a ha
  by_cases hpt : prediction a = truth a
  · refine mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp ha).1, ?_⟩)
    have hne := (mem_filter.mp ha).2
    intro hrt
    exact hne (hpt.trans hrt.symm)
  · exact mem_union_left _ (mem_filter.mpr ⟨ha, hpt⟩)

theorem row_error_bound {α : Type*} [DecidableEq α] (S : Finset α)
    (prediction reference truth : α → Bool) (r : ℕ)
    (href : 3 * r * (disagreements S reference truth).card ≤ S.card)
    (hclose : 3 * r * (disagreements S prediction reference).card ≤ 2 * S.card) :
    r * (disagreements S prediction truth).card ≤ S.card := by
  have ht := disagreements_triangle S prediction reference truth
  have hm := Nat.mul_le_mul_left (3 * r) ht
  nlinarith

theorem reconciliation_error_half {α : Type*} [DecidableEq α] (S : Finset α)
    (prediction reference truth : α → Bool) (r : ℕ) (hr : 0 < r)
    (href : 3 * r * (disagreements S reference truth).card ≤ S.card)
    (hfar : 2 * S.card < 3 * r * (disagreements S prediction reference).card) :
    (disagreements S prediction reference).card ≤
      2 * (disagreements (disagreements S prediction reference) prediction truth).card := by
  have ht := disagreement_error_cover S prediction reference truth
  have hm := Nat.mul_le_mul_left (3 * r) ht
  nlinarith

def findBadRow {N m : ℕ} (rows : Fin N → Finset (Fin m))
    (reference : Fin N → Fin m → Bool) (prediction : Fin m → Bool) (r : ℕ) : Option (Fin N) :=
  (List.finRange N).find? (fun v => decide
    (2 * (rows v).card < 3 * r * (disagreements (rows v) prediction (reference v)).card))

theorem findBadRow_some {N m : ℕ} (rows : Fin N → Finset (Fin m))
    (reference : Fin N → Fin m → Bool) (prediction : Fin m → Bool) (r : ℕ) {v : Fin N}
    (hv : findBadRow rows reference prediction r = some v) :
    2 * (rows v).card < 3 * r * (disagreements (rows v) prediction (reference v)).card := by
  have h := List.find?_some hv
  exact of_decide_eq_true h

theorem findBadRow_none {N m : ℕ} (rows : Fin N → Finset (Fin m))
    (reference : Fin N → Fin m → Bool) (prediction : Fin m → Bool) (r : ℕ)
    (hn : findBadRow rows reference prediction r = none) (v : Fin N) :
    3 * r * (disagreements (rows v) prediction (reference v)).card ≤ 2 * (rows v).card := by
  have h := List.find?_eq_none.mp hn v (List.mem_finRange v)
  simpa using h

theorem findBadRow_nonempty {N m : ℕ} (rows : Fin N → Finset (Fin m))
    (reference : Fin N → Fin m → Bool) (prediction : Fin m → Bool) (r : ℕ) {v : Fin N}
    (hv : findBadRow rows reference prediction r = some v) :
    (disagreements (rows v) prediction (reference v)).Nonempty := by
  have h := findBadRow_some rows reference prediction r hv
  apply card_pos.mp
  by_contra hz
  have hc : (disagreements (rows v) prediction (reference v)).card = 0 := by omega
  simp [hc] at h

end GeneralizedSorting
