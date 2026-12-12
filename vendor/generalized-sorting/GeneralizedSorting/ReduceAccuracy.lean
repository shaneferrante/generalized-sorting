import GeneralizedSorting.ReduceValidity

namespace GeneralizedSorting

open Finset

theorem reduceGood_relabelled {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (p : PairPrediction N) (h : HiddenOrder G) (out : ReduceOutput G)
    (hg : ReduceGood (relabelled entry p) h out) : ReduceGood entry h out :=
  ⟨reduceValid_relabelled entry p h out hg.1, hg.2.1, hg.2.2.1,
    by simpa [relabelled_card] using hg.2.2.2⟩

theorem reduceAfterLearner_failure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (accuracy : ℕ) (s : LocalState N entry.arcs.card (localMistakeCap N)) (h : HiddenOrder G)
    (hs : GraphPredictionSuccess entry h (learnerParameter N entry.arcs.card) s)
    (hn : 0 < N) (hm : 0 < entry.arcs.card) (ha : 0 < accuracy)
    (hdense : 16 * (N : ℝ) * Real.sqrt (((degreeIndices N).card : ℝ) * N) ≤ entry.arcs.card) :
    eventProbability ((reduceAfterLearner entry accuracy s).law (fun q => q.answer h))
      (reduceFailure entry h) ≤ ((degreeIndices N).card : ℝ) ^ 2 / accuracy := by
  classical
  obtain ⟨hQ, p, hp, hacc⟩ := hs
  rw [reduceAfterLearner, hp, QueryProgram.law_map]
  have hm' : 0 < (relabelled entry p).arcs.card := by simpa [relabelled_card] using hm
  have hacc' : RowAccurate h (relabelled entry p).arcs
      (learnerParameter N (relabelled entry p).arcs.card) := by simpa [relabelled_card] using hacc
  apply (eventProbability_map_bad_le _ _ _
    (sweepBadStates (relabelled entry p) bucketJob h univ) ?_).trans
    (allBucketsProgram_failure (relabelled entry p) accuracy s.known h hn hm' ha hacc' hQ)
  intro out ho hg
  have hg' : SweepGood (relabelled entry p) bucketJob h univ out := by simpa [sweepBadStates] using hg
  have hstored := (allBucketsProgram_support (relabelled entry p) accuracy s.known h hQ out ho).2.2
  have hgood := reduceAssemble_good (relabelled entry p) out h hg' hstored hn hm'
    (by simpa [relabelled_card] using hdense)
  simpa [reduceFailure] using reduceGood_relabelled entry p h _ hgood

theorem reduceProgram_failure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (accuracy : ℕ) (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G) (hQ : Compatible Q h.rank)
    (hn : 0 < N) (hm : 0 < entry.arcs.card) (ha : 0 < accuracy)
    (hdense : 16 * (N : ℝ) * Real.sqrt (((degreeIndices N).card : ℝ) * N) ≤ entry.arcs.card) :
    eventProbability ((reduceProgram entry accuracy Q).law (fun q => q.answer h))
      (reduceFailure entry h) ≤ (1 + ((degreeIndices N).card : ℝ) ^ 2) / accuracy := by
  classical
  let p := (graphPredictProgram entry (learnerParameter N entry.arcs.card) accuracy Q).law (fun q => q.answer h)
  let B := graphPredictionFailure entry h (learnerParameter N entry.arcs.card)
  have hpoint : ∀ s, eventProbability ((reduceAfterLearner entry accuracy s).law (fun q => q.answer h))
      (reduceFailure entry h) ≤ (if s ∈ B then 1 else 0) + ((degreeIndices N).card : ℝ) ^ 2 / accuracy := by
    intro s
    by_cases hb : s ∈ B
    · simp only [hb, if_true]
      exact (eventProbability_le_one _ _).trans (le_add_of_nonneg_right (by positivity))
    · have hg : GraphPredictionSuccess entry h (learnerParameter N entry.arcs.card) s := by
        simpa [B, graphPredictionFailure] using hb
      simpa [hb] using reduceAfterLearner_failure entry accuracy s h hg hn hm ha hdense
  have hbound := finiteExpect_mono p hpoint
  rw [finiteExpect_add, finiteExpect_const] at hbound
  have hfirst := graphPredictProgram_failure entry h (learnerParameter N entry.arcs.card) accuracy
    (learnerParameter_positive N entry.arcs.card hn hm) ha Q hQ
  rw [reduceProgram, QueryProgram.law_bind, eventProbability, finiteExpect_bind]
  change finiteExpect p (fun s => eventProbability _ _) ≤ _
  apply hbound.trans
  calc
    _ ≤ (accuracy : ℝ)⁻¹ + ((degreeIndices N).card : ℝ) ^ 2 / accuracy := add_le_add_right hfirst _
    _ = _ := by rw [add_div, one_div]

end GeneralizedSorting
