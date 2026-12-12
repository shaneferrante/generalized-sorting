import Mathlib.Tactic

/-!
# Historical first-element charging

This finite hypergraph lemma counts objects by removing a low-incidence element
and charging the objects destroyed at that step. The intended application has
edges as elements and four-cycles as objects. The identification with the
oriented rectangle witness count is a separate bridge obligation.
-/

namespace GeneralizedSorting

variable {α : Type*} [DecidableEq α]

def localIncidence (C : Finset (Finset α)) (S : Finset α) (e : α) : ℕ :=
  (C.filter (fun c => c ⊆ S ∧ e ∈ c)).card

theorem localIncidence_mono {C D : Finset (Finset α)} (hCD : C ⊆ D)
    (S : Finset α) (e : α) : localIncidence C S e ≤ localIncidence D S e := by
  apply Finset.card_le_card
  intro c hc
  obtain ⟨hc, hp⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨hCD hc, hp⟩

/-- Degeneracy bounds the number of nonempty contained objects. -/
theorem historical_charge (E : Finset α) (C : Finset (Finset α)) (T : ℕ)
    (contained : ∀ c ∈ C, c ⊆ E)
    (nonempty : ∀ c ∈ C, c.Nonempty)
    (low : ∀ S ⊆ E, S.Nonempty → ∃ e ∈ S, localIncidence C S e ≤ T) :
    C.card ≤ T * E.card := by
  induction E using Finset.strongInductionOn generalizing C with
  | _ E ih =>
    by_cases hne : E.Nonempty
    · obtain ⟨e, he, hlow⟩ := low E (Finset.Subset.refl _) hne
      let D := C.filter (fun c => e ∉ c)
      have hDC : D ⊆ C := Finset.filter_subset _ _
      have hDcontained : ∀ c ∈ D, c ⊆ E.erase e := by
        intro c hc
        obtain ⟨hcC, hce⟩ := Finset.mem_filter.mp hc
        intro x hx
        apply Finset.mem_erase.mpr
        refine ⟨?_, contained c hcC hx⟩
        intro hxe
        exact hce (hxe ▸ hx)
      have hDnonempty : ∀ c ∈ D, c.Nonempty := fun c hc => nonempty c (hDC hc)
      have hDlow : ∀ S ⊆ E.erase e, S.Nonempty →
          ∃ x ∈ S, localIncidence D S x ≤ T := by
        intro S hS hSne
        obtain ⟨x, hx, hxl⟩ := low S (hS.trans (Finset.erase_subset _ _)) hSne
        exact ⟨x, hx, (localIncidence_mono hDC S x).trans hxl⟩
      have hbound := ih (E.erase e) (Finset.erase_ssubset he) D
        hDcontained hDnonempty hDlow
      have heq : C.filter (fun c => c ⊆ E ∧ e ∈ c) = C.filter (fun c => e ∈ c) := by
        ext c
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hc, _, hec⟩
          exact ⟨hc, hec⟩
        · rintro ⟨hc, hec⟩
          exact ⟨hc, contained c hc, hec⟩
      unfold localIncidence at hlow
      rw [heq] at hlow
      have hsplit : (C.filter (fun c => e ∈ c)).card + D.card = C.card :=
        Finset.filter_card_add_filter_neg_card_eq_card _
      have hcard := Finset.card_erase_add_one he
      calc
        C.card = (C.filter (fun c => e ∈ c)).card + D.card := hsplit.symm
        _ ≤ T + T * (E.erase e).card := Nat.add_le_add hlow hbound
        _ = T * E.card := by rw [← hcard]; ring
    · have hE : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hC : C = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro c hc
        have hc0 : c = ∅ := Finset.subset_empty.mp (hE ▸ contained c hc)
        have hn := nonempty c hc
        simp [hc0] at hn
      simp [hC]

end GeneralizedSorting
