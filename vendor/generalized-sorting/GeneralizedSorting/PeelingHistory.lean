import GeneralizedSorting.PeelingBound

/-! Historical peeling across successive cores. The invariant retains the
remaining core in the comparison set, so cycles spanning different phases are
charged to their earliest removed edge. Arbitrary intervening core deletions
are allowed; an isolated peelability assertion would not suffice.
-/

namespace GeneralizedSorting

open Finset

def PeelingHistory {n : ℕ} (B P : Finset (Fin n × Fin n)) (T : ℕ) : Prop :=
  ∀ S ⊆ B ∪ P, (S ∩ B).Nonempty →
    ∃ e ∈ S ∩ B, (witnesses S e.1 e.2).card < T

theorem peelFuel_earliest {n : ℕ} (T fuel : ℕ) (P : Finset (Fin n × Fin n))
    (S : Finset (Fin n × Fin n)) (hS : S ⊆ P)
    (hne : (S ∩ (peelFuel T fuel P).2).Nonempty) :
    ∃ e ∈ S ∩ (peelFuel T fuel P).2, (witnesses S e.1 e.2).card < T := by
  induction fuel generalizing P with
  | zero => simp [peelFuel] at hne
  | succ fuel ih =>
    cases hc : chooseBad P T with
    | none => simp [peelFuel, hc] at hne
    | some e =>
      by_cases he : e ∈ S
      · refine ⟨e, mem_inter.mpr ⟨he, ?_⟩, ?_⟩
        · simp [peelFuel, hc]
        · exact (card_le_card (witnesses_mono hS e.1 e.2)).trans_lt (chooseBad_some hc).2
      · have hsub : S ⊆ P.erase e := by
          intro x hx
          exact mem_erase.mpr ⟨fun h => he (h ▸ hx), hS hx⟩
        have hchild : (S ∩ (peelFuel T fuel (P.erase e)).2).Nonempty := by
          obtain ⟨x, hx⟩ := hne
          obtain ⟨hxS, hxB⟩ := mem_inter.mp hx
          simp only [peelFuel, hc, mem_insert] at hxB
          exact ⟨x, mem_inter.mpr ⟨hxS, hxB.resolve_left (fun h => he (h ▸ hxS))⟩⟩
        obtain ⟨x, hx, hl⟩ := ih (P.erase e) hsub hchild
        refine ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, ?_⟩, hl⟩
        simp only [peelFuel, hc, mem_insert]
        exact Or.inr (mem_inter.mp hx).2

theorem peel_history {n : ℕ} (P : Finset (Fin n × Fin n)) (T : ℕ) :
    PeelingHistory (peel P T).2 (peel P T).1 T := by
  intro S hS hne
  have hsub : S ⊆ P := by simpa [union_comm, peel_partition] using hS
  exact peelFuel_earliest T P.card P S hsub hne

theorem PeelingHistory.empty {n : ℕ} (P : Finset (Fin n × Fin n)) (T : ℕ) :
    PeelingHistory ∅ P T := by
  intro S _ hne
  simp at hne

theorem PeelingHistory.restrict {n : ℕ} {B P R : Finset (Fin n × Fin n)} {T : ℕ}
    (hist : PeelingHistory B P T) (hRP : R ⊆ P) : PeelingHistory B R T := by
  intro S hS hne
  exact hist S (hS.trans (union_subset_union (Subset.refl _) hRP)) hne

/-- Concatenate histories whose second input is the first remaining core. -/
theorem PeelingHistory.append {n : ℕ} {B P C R : Finset (Fin n × Fin n)} {T : ℕ}
    (hist : PeelingHistory B P T) (next : PeelingHistory C R T)
    (hCR : C ∪ R ⊆ P) : PeelingHistory (B ∪ C) R T := by
  intro S hS hne
  by_cases hb : (S ∩ B).Nonempty
  · have hsub : S ⊆ B ∪ P := by
      intro e he
      rcases mem_union.mp (hS he) with hBC | hR
      · rcases mem_union.mp hBC with hB | hC
        · exact mem_union_left _ hB
        · exact mem_union_right _ (hCR (mem_union_left _ hC))
      · exact mem_union_right _ (hCR (mem_union_right _ hR))
    obtain ⟨e, he, hl⟩ := hist S hsub hb
    exact ⟨e, mem_inter.mpr ⟨(mem_inter.mp he).1,
      mem_union_left _ (mem_inter.mp he).2⟩, hl⟩
  · have hno : ∀ e ∈ S, e ∉ B := by
      intro e he hB
      exact hb ⟨e, mem_inter.mpr ⟨he, hB⟩⟩
    have hsub : S ⊆ C ∪ R := by
      intro e he
      rcases mem_union.mp (hS he) with hBC | hR
      · exact mem_union_left _ ((mem_union.mp hBC).resolve_left (hno e he))
      · exact mem_union_right _ hR
    have hnC : (S ∩ C).Nonempty := by
      obtain ⟨e, he⟩ := hne
      obtain ⟨heS, heBC⟩ := mem_inter.mp he
      exact ⟨e, mem_inter.mpr ⟨heS, (mem_union.mp heBC).resolve_left (hno e heS)⟩⟩
    obtain ⟨e, he, hl⟩ := next S hsub hnC
    exact ⟨e, mem_inter.mpr ⟨(mem_inter.mp he).1,
      mem_union_right _ (mem_inter.mp he).2⟩, hl⟩

theorem PeelingHistory.advance {n : ℕ} {B P R : Finset (Fin n × Fin n)} {T : ℕ}
    (hist : PeelingHistory B P T) (hR : R ⊆ (peel P T).1) :
    PeelingHistory (B ∪ (peel P T).2) R T := by
  apply (hist.append (peel_history P T) ?_).restrict hR
  rw [union_comm, peel_partition]

theorem PeelingHistory.peelable {n : ℕ} {B P : Finset (Fin n × Fin n)} {T : ℕ}
    (hist : PeelingHistory B P T) : IsPeelable B T := by
  intro S hS hne
  have hn : (S ∩ B).Nonempty := by simpa [inter_eq_left.mpr hS] using hne
  obtain ⟨e, he, hl⟩ := hist S (hS.trans subset_union_left) hn
  exact ⟨e, (mem_inter.mp he).1, hl⟩

/-- One public phase: peel, discard any selected core edges, retain the history. -/
def historyStage {n : ℕ} (T : ℕ) (removed : Finset (Fin n × Fin n))
    (state : Finset (Fin n × Fin n) × Finset (Fin n × Fin n)) :=
  let result := peel state.1 T
  (result.1 \ removed, state.2 ∪ result.2)

theorem historyStage_preserves {n : ℕ} (T : ℕ) (removed : Finset (Fin n × Fin n))
    (state : Finset (Fin n × Fin n) × Finset (Fin n × Fin n))
    (hist : PeelingHistory state.2 state.1 T) :
    PeelingHistory (historyStage T removed state).2 (historyStage T removed state).1 T :=
  hist.advance sdiff_subset

def historicalPeel {n : ℕ} (T : ℕ) (P : Finset (Fin n × Fin n))
    (removals : List (Finset (Fin n × Fin n))) :=
  removals.foldl (fun state removed => historyStage T removed state) (P, ∅)

theorem history_fold_preserves {n : ℕ} (T : ℕ)
    (removals : List (Finset (Fin n × Fin n)))
    (state : Finset (Fin n × Fin n) × Finset (Fin n × Fin n))
    (hist : PeelingHistory state.2 state.1 T) :
    let out := removals.foldl (fun st removed => historyStage T removed st) state
    PeelingHistory out.2 out.1 T := by
  induction removals generalizing state with
  | nil => exact hist
  | cons removed rest ih => exact ih _ (historyStage_preserves T removed state hist)

theorem historicalPeel_peelable {n : ℕ} (T : ℕ) (P : Finset (Fin n × Fin n))
    (removals : List (Finset (Fin n × Fin n))) :
    IsPeelable (historicalPeel T P removals).2 T :=
  (history_fold_preserves T removals (P, ∅) (PeelingHistory.empty P T)).peelable

/-- The entire chronological history has the one-pass quantitative bound. -/
theorem historical_bucket_size_bound {n : ℕ} (L R : Finset (Fin n))
    (B P : Finset (Fin n × Fin n)) (threshold : ℝ) (ht : 0 ≤ threshold)
    (hist : PeelingHistory B P ⌈threshold⌉₊)
    (hsupport : ∀ e ∈ B, e.1 ∈ L ∧ e.2 ∈ R) :
    (B.card : ℝ) ≤ (32 * threshold * (L.card : ℝ) ^ 2 * (R.card : ℝ) ^ 2) ^ (1 / 3 : ℝ) +
      2 * ((L.card : ℝ) * Real.sqrt R.card + (R.card : ℝ) * Real.sqrt L.card) := by
  apply bucket_size_bound L R B threshold ht hsupport
  apply (bucket_fourCycleCount_le L R B).trans
  apply peelable_fourCycleCount_real_bound B _ hist.peelable threshold
  by_cases hz : ⌈threshold⌉₊ = 0
  · simpa [hz] using ht
  · exact (Nat.lt_ceil.mp (by omega : ⌈threshold⌉₊ - 1 < ⌈threshold⌉₊)).le

end GeneralizedSorting
