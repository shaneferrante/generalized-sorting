import GeneralizedSorting.ReduceProgram

namespace GeneralizedSorting

open Finset

theorem underlyingEdges_symm {N : ℕ} (P : Finset (Fin N × Fin N)) (u v : Fin N) :
    underlyingEdges P u v ↔ underlyingEdges P v u := or_comm

theorem underlyingEdges_mono {N : ℕ} {P Q : Finset (Fin N × Fin N)} (h : P ⊆ Q)
    {u v : Fin N} (he : underlyingEdges P u v) : underlyingEdges Q u v :=
  he.imp (fun hx => h hx) (fun hx => h hx)

theorem underlyingEdges_reorient {N : ℕ} (P : Finset (Fin N × Fin N))
    (p : PairPrediction N) (e : Fin N × Fin N) :
    underlyingEdges P (reorient p e).1 (reorient p e).2 ↔ underlyingEdges P e.1 e.2 := by
  rcases reorient_cases p e with he | he
  · rw [he]
  · rw [he]; exact underlyingEdges_symm P _ _

theorem reduceValid_relabelled {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (p : PairPrediction N) (h : HiddenOrder G) (out : ReduceOutput G)
    (hv : ReduceValid (relabelled entry p) h out) : ReduceValid entry h out := by
  refine ⟨hv.1, ?_, ?_, ?_⟩
  · intro u v he; exact (relabelled_underlying entry p u v).mp (hv.2.1 u v he)
  · intro u v he; exact (relabelled_underlying entry p u v).mp (hv.2.2.1 u v he)
  · intro e he
    have hc := hv.2.2.2 (reorient p e) (mem_image.mpr ⟨e, he, rfl⟩)
    simpa only [underlyingEdges_reorient] using hc

theorem reduceAbort_valid {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G) (hQ : Compatible Q h.rank) :
    ReduceValid entry h (reduceAbort entry Q) := by
  refine ⟨hQ, ?_, fun _ _ he => he, ?_⟩
  · intro u v he; exact underlyingEdges_mono inter_subset_left he
  · intro e he; exact Or.inr (Or.inl (Or.inl he))

theorem reduceAssemble_valid {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (s : BucketSweepState N (BucketIndex N)) (h : HiddenOrder G)
    (hv : SweepValid entry bucketJob h univ s) (hstored : SweepStoredKnown s) :
    ReduceValid entry h (reduceAssemble entry s) := by
  refine ⟨hv.1, ?_, ?_, ?_⟩
  · intro u v he; exact underlyingEdges_mono inter_subset_left he
  · intro u v he; exact underlyingEdges_mono inter_subset_left he
  · intro e he
    rcases mem_union.mp (sweep_valid_cover entry h s hv he) with hcd | hr
    · rcases mem_union.mp hcd with hc | hd
      · exact Or.inl (Or.inl (mem_inter.mpr ⟨he, hc⟩))
      · exact Or.inr (Or.inl (Or.inl (mem_inter.mpr ⟨he, hd⟩)))
    · exact Or.inr (Or.inr (sweep_valid_resolved entry h s hv hstored e hr))

theorem reduceAssemble_good {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (s : BucketSweepState N (BucketIndex N)) (h : HiddenOrder G)
    (hs : SweepGood entry bucketJob h univ s) (hstored : SweepStoredKnown s)
    (hn : 0 < N) (hm : 0 < entry.arcs.card)
    (hdense : 16 * (N : ℝ) * Real.sqrt (((degreeIndices N).card : ℝ) * N) ≤ entry.arcs.card) :
    ReduceGood entry h (reduceAssemble entry s) := by
  refine ⟨reduceAssemble_valid entry s h ⟨hs.1, fun i hi => (hs.2 i hi).1⟩ hstored, rfl, ?_, ?_⟩
  · apply (card_le_card ?_).trans (sweep_core_errors entry h s hs)
    intro e he
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp he).1).2, (mem_filter.mp he).2⟩
  · have hc : (reduceAssemble entry s).leftover.arcs.card ≤
        (bucketUnion (fun i j => (sweepFamily s i j).discarded)).card := card_le_card inter_subset_right
    exact (Nat.mul_le_mul_left 2 hc).trans (sweep_discarded_halving entry h s hs hn hm hdense)

theorem reduceAfterLearner_support {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (accuracy : ℕ) (s : LocalState N entry.arcs.card (localMistakeCap N))
    (h : HiddenOrder G) (hQ : Compatible s.known h.rank) (out : ReduceOutput G)
    (ho : out ∈ ((reduceAfterLearner entry accuracy s).law (fun q => q.answer h)).support) :
    s.known ⊆ out.known ∧ ReduceValid entry h out := by
  unfold reduceAfterLearner at ho
  cases hp : s.status with
  | running =>
    rw [hp, QueryProgram.law, PMF.mem_support_pure_iff] at ho
    subst out; exact ⟨Subset.rfl, reduceAbort_valid entry s.known h hQ⟩
  | failed =>
    rw [hp, QueryProgram.law, PMF.mem_support_pure_iff] at ho
    subst out; exact ⟨Subset.rfl, reduceAbort_valid entry s.known h hQ⟩
  | finished p =>
    rw [hp, QueryProgram.law_map] at ho
    obtain ⟨sweep, hsw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
    have hs := allBucketsProgram_support (relabelled entry p) accuracy s.known h hQ sweep hsw
    have hv := allBucketsProgram_valid (relabelled entry p) accuracy s.known h hQ sweep hsw
    exact ⟨hs.1, reduceValid_relabelled entry p h _ (reduceAssemble_valid _ sweep h hv hs.2.2)⟩

theorem reduceProgram_support {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (accuracy : ℕ) (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G) (hQ : Compatible Q h.rank)
    (out : ReduceOutput G) (ho : out ∈ ((reduceProgram entry accuracy Q).law (fun q => q.answer h)).support) :
    Q ⊆ out.known ∧ ReduceValid entry h out := by
  rw [reduceProgram, QueryProgram.law_bind] at ho
  obtain ⟨s, hs, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
  have hl := localPredictProgram_support_known (entryQuery entry) (incidentIndices entry) h
    (learnerParameter N entry.arcs.card) accuracy Q hQ s hs
  have hr := reduceAfterLearner_support entry accuracy s h hl.2 out ho
  exact ⟨hl.1.trans hr.1, hr.2⟩

end GeneralizedSorting
