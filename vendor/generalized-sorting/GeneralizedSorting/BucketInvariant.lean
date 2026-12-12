import GeneralizedSorting.BucketProgram

/-! Deterministic partition, historical peeling and public-knowledge invariants.
These hold even on statistical failures; they do not assert final error accuracy.
-/

namespace GeneralizedSorting

open Finset

structure BucketInvariant {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (initial : Finset (Fin N × Fin N)) (T : ℕ) (s : BucketState N) : Prop where
  known : Compatible s.known h.rank
  core : s.core ⊆ initial
  discarded : s.discarded ⊆ initial
  resolved : s.resolved ⊆ initial
  cover : initial ⊆ s.core ∪ s.discarded ∪ s.resolved
  history : PeelingHistory s.discarded s.core T
  answers : ∀ e ∈ s.resolved, e ∈ s.known ∨ (e.2, e.1) ∈ s.known

theorem bucketInitial_invariant {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (initial Q : Finset (Fin N × Fin N)) (T : ℕ) (hQ : Compatible Q h.rank) :
    BucketInvariant h initial T (bucketInitial initial Q) := by
  refine ⟨hQ, Subset.rfl, empty_subset _, empty_subset _, ?_, PeelingHistory.empty initial T, ?_⟩
  · simp [bucketInitial]
  · simp [bucketInitial]

theorem bucketPeel_invariant {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (initial : Finset (Fin N × Fin N)) (T : ℕ) (s : BucketState N)
    (hs : BucketInvariant h initial T s) : BucketInvariant h initial T (bucketPeel T s) := by
  have hpart := peel_partition s.core T
  have hC : (peel s.core T).1 ⊆ s.core := by
    intro e he; rw [← hpart]; exact mem_union_left _ he
  have hB : (peel s.core T).2 ⊆ s.core := by
    intro e he; rw [← hpart]; exact mem_union_right _ he
  refine ⟨hs.known, hC.trans hs.core, union_subset hs.discarded (hB.trans hs.core),
    hs.resolved, ?_, hs.history.advance (Subset.refl _), hs.answers⟩
  intro e he
  rcases mem_union.mp (hs.cover he) with hCD | hR
  · rcases mem_union.mp hCD with hC0 | hD
    · rw [← hpart] at hC0
      rcases mem_union.mp hC0 with hC1 | hB1
      · exact mem_union_left _ (mem_union_left _ hC1)
      · exact mem_union_left _ (mem_union_right _ (mem_union_right _ hB1))
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _ hD))
  · exact mem_union_right _ hR

theorem bucketInvariant_update_known {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (initial : Finset (Fin N × Fin N)) (T : ℕ) (s : BucketState N)
    (hs : BucketInvariant h initial T s) (Q : Finset (Fin N × Fin N))
    (hQ : Compatible Q h.rank) (hext : s.known ⊆ Q) (status : BucketStatus) :
    BucketInvariant h initial T { s with known := Q, status := status } := by
  refine ⟨hQ, hs.core, hs.discarded, hs.resolved, hs.cover, hs.history, ?_⟩
  intro e he
  exact (hs.answers e he).imp (fun hx => hext hx) (fun hx => hext hx)

theorem bucketExpanded_invariant {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (initial : Finset (Fin N × Fin N)) (T : ℕ) (s : BucketState N)
    (hs : BucketInvariant h initial T s) (e : Fin N × Fin N)
    (out : Finset (Fin N × Fin N) × Finset (Fin N × Fin N))
    (hQ : Compatible out.1 h.rank) (hext : s.known ⊆ out.1)
    (hcenter : (e.2, e.1) ∈ out.1) (hcert : out.2 ⊆ out.1) :
    BucketInvariant h initial T (bucketExpanded s e out) := by
  refine ⟨hQ, sdiff_subset.trans hs.core, hs.discarded,
    union_subset hs.resolved (inter_subset_left.trans hs.core), ?_,
    hs.history.restrict sdiff_subset, ?_⟩
  · intro x hx
    rcases mem_union.mp (hs.cover hx) with hCD | hR
    · rcases mem_union.mp hCD with hC | hD
      · by_cases hr : x ∈ insert e out.2
        · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hC, hr⟩))
        · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hC, hr⟩))
      · exact mem_union_left _ (mem_union_right _ hD)
    · exact mem_union_right _ (mem_union_left _ hR)
  · intro x hx
    rcases mem_union.mp hx with hR | hnew
    · exact (hs.answers x hR).imp (fun hx => hext hx) (fun hx => hext hx)
    · rcases mem_insert.mp (mem_inter.mp hnew).2 with rfl | hC
      · exact Or.inr hcenter
      · exact Or.inl (hcert hC)

theorem expansionOutcome_center {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (e : Fin N × Fin N) (h : HiddenOrder G)
    (he : e ∈ entry.arcs) (hinv : h.Before e.2 e.1) :
    (e.2, e.1) ∈ (expansionOutcome entry P Q e.1 e.2 (fun q => q.answer h)).1 := by
  have hside : e ∈ sideArcs entry.arcs e.1 e.2 := mem_filter.mpr ⟨he, Or.inl rfl⟩
  obtain ⟨q, hq, ht, hh⟩ := arcQueries_contains (sideArcs entry.arcs e.1 e.2)
    (fun _ he => entry.legal (mem_filter.mp he).1) e hside
  have ha : q.answer h = false := by
    simpa [Query.answer, ht, hh, HiddenOrder.Before] using h.before_asymm hinv
  have hk := queryAllOutcome_contains (fun q => q.answer h) (sideQueries entry e.1 e.2) Q q hq
  apply mem_union_left
  simpa [answerArc, ha, ht, hh] using hk

theorem bucketAfterTest_invariant {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (initial : Finset (Fin N × Fin N)) (T Du Dv : ℕ) (h : HiddenOrder G)
    (s : BucketState N) (hs : BucketInvariant h initial T s)
    (tested : TestOutput N entry.arcs.card) (hQ : Compatible tested.1 h.rank)
    (hext : s.known ⊆ tested.1)
    (inverted : ∀ i, tested.2 = some i → h.Before (arcAt entry.arcs i).2 (arcAt entry.arcs i).1)
    (out : BucketState N)
    (ho : out ∈ ((bucketAfterTest entry Du Dv s tested).law (fun q => q.answer h)).support) :
    s.known ⊆ out.known ∧ BucketInvariant h initial T out := by
  unfold bucketAfterTest at ho
  cases hi : tested.2 with
  | none =>
    simp only [hi, QueryProgram.law, PMF.mem_support_pure_iff] at ho
    subst out
    exact ⟨hext, bucketInvariant_update_known h initial T s hs _ hQ hext _⟩
  | some i =>
    simp only [hi] at ho
    split_ifs at ho with hc
    · rw [QueryProgram.law_map, expansionProgram_law, PMF.pure_map, PMF.mem_support_pure_iff] at ho
      subst out
      have hk := expansionOutcome_known entry s.core tested.1 (arcAt entry.arcs i).1
        (arcAt entry.arcs i).2 h hQ
      refine ⟨hext.trans hk.1, bucketExpanded_invariant h initial T s hs _ _ hk.2 (hext.trans hk.1) ?_ ?_⟩
      · exact expansionOutcome_center entry s.core tested.1 _ h (arcAt_mem _ _) (inverted i hi)
      · exact subset_union_right
    · rw [QueryProgram.law, PMF.mem_support_pure_iff] at ho
      subst out
      exact ⟨hext, bucketInvariant_update_known h initial T s hs _ hQ hext _⟩

theorem bucketStep_invariant {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (initial : Finset (Fin N × Fin N)) (T R confidence Du Dv : ℕ) (h : HiddenOrder G)
    (s : BucketState N) (hs : BucketInvariant h initial T s) (out : BucketState N)
    (ho : out ∈ ((bucketStep entry T R confidence Du Dv s).law (fun q => q.answer h)).support) :
    s.known ⊆ out.known ∧ BucketInvariant h initial T out := by
  unfold bucketStep at ho
  cases hstatus : s.status with
  | failed =>
    simp only [hstatus, QueryProgram.law, PMF.mem_support_pure_iff] at ho
    subst out
    exact ⟨Subset.rfl, hs⟩
  | finished =>
    simp only [hstatus, QueryProgram.law, PMF.mem_support_pure_iff] at ho
    subst out
    exact ⟨Subset.rfl, hs⟩
  | running =>
    simp only [hstatus] at ho
    split_ifs at ho with hempty
    · rw [QueryProgram.law, PMF.mem_support_pure_iff] at ho
      subst out
      have hp := bucketPeel_invariant h initial T s hs
      exact ⟨Subset.rfl, bucketInvariant_update_known h initial T _ hp _ hp.known (Subset.refl _) _⟩
    · rw [QueryProgram.law_bind] at ho
      obtain ⟨tested, ht, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
      have hp := bucketPeel_invariant h initial T s hs
      have hk := subsetTest_support_sound (entryQuery entry) (fun _ => true) h _ hp.known _ R confidence tested ht
      apply bucketAfterTest_invariant entry initial T Du Dv h _ hp tested hk.2 hk.1 _ out ho
      intro i hi
      exact (arcTest_inversion entry _ _ R confidence h tested ht i hi).2

end GeneralizedSorting
