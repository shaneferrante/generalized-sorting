import GeneralizedSorting.HistoricalCharge

/-! Historical charging for represented objects with a finite edge support.
Distinct representations may share their support; all are counted separately.
-/

namespace GeneralizedSorting

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def supportIncidence (C : Finset β) (support : β → Finset α) (S : Finset α) (e : α) : ℕ :=
  (C.filter (fun c => support c ⊆ S ∧ e ∈ support c)).card

omit [DecidableEq β] in
theorem supportIncidence_mono {C D : Finset β} (hCD : C ⊆ D)
    (support : β → Finset α) (S : Finset α) (e : α) :
    supportIncidence C support S e ≤ supportIncidence D support S e := by
  apply Finset.card_le_card
  intro c hc
  obtain ⟨hc, hp⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨hCD hc, hp⟩

omit [DecidableEq β] in
theorem support_historical_charge (E : Finset α) (C : Finset β)
    (support : β → Finset α) (T : ℕ)
    (contained : ∀ c ∈ C, support c ⊆ E)
    (nonempty : ∀ c ∈ C, (support c).Nonempty)
    (low : ∀ S ⊆ E, S.Nonempty → ∃ e ∈ S, supportIncidence C support S e ≤ T) :
    C.card ≤ T * E.card := by
  induction E using Finset.strongInductionOn generalizing C with
  | _ E ih =>
    by_cases hne : E.Nonempty
    · obtain ⟨e, he, hlow⟩ := low E (Finset.Subset.refl _) hne
      let D := C.filter (fun c => e ∉ support c)
      have hDC : D ⊆ C := Finset.filter_subset _ _
      have hDcontained : ∀ c ∈ D, support c ⊆ E.erase e := by
        intro c hc
        obtain ⟨hcC, hce⟩ := Finset.mem_filter.mp hc
        intro x hx
        apply Finset.mem_erase.mpr
        refine ⟨?_, contained c hcC hx⟩
        intro hxe
        exact hce (hxe ▸ hx)
      have hDnonempty : ∀ c ∈ D, (support c).Nonempty := fun c hc => nonempty c (hDC hc)
      have hDlow : ∀ S ⊆ E.erase e, S.Nonempty →
          ∃ x ∈ S, supportIncidence D support S x ≤ T := by
        intro S hS hSne
        obtain ⟨x, hx, hxl⟩ := low S (hS.trans (Finset.erase_subset _ _)) hSne
        exact ⟨x, hx, (supportIncidence_mono hDC support S x).trans hxl⟩
      have hbound := ih (E.erase e) (Finset.erase_ssubset he) D
        hDcontained hDnonempty hDlow
      have heq : C.filter (fun c => support c ⊆ E ∧ e ∈ support c) =
          C.filter (fun c => e ∈ support c) := by
        ext c
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hc, _, hec⟩
          exact ⟨hc, hec⟩
        · rintro ⟨hc, hec⟩
          exact ⟨hc, contained c hc, hec⟩
      unfold supportIncidence at hlow
      rw [heq] at hlow
      have hsplit : (C.filter (fun c => e ∈ support c)).card + D.card = C.card :=
        Finset.filter_card_add_filter_neg_card_eq_card _
      have hcard := Finset.card_erase_add_one he
      calc
        C.card = (C.filter (fun c => e ∈ support c)).card + D.card := hsplit.symm
        _ ≤ T + T * (E.erase e).card := Nat.add_le_add hlow hbound
        _ = T * E.card := by rw [← hcard]; ring
    · have hE : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hC : C = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro c hc
        have hc0 : support c = ∅ := Finset.subset_empty.mp (hE ▸ contained c hc)
        have hn := nonempty c hc
        simp [hc0] at hn
      simp [hC]

end GeneralizedSorting
