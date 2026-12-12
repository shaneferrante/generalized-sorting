import GeneralizedSorting.IncidentAccuracy
import GeneralizedSorting.BucketDegree

/-! The actual local learner supplies the orientation and row accuracy needed
by bucket processing. All edge counts and degrees remain those of the public
input edge set, irrespective of the predicted directions.
-/

namespace GeneralizedSorting

open Finset

def graphPredictProgram {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (r accuracy : ℕ) (Q : Finset (Fin N × Fin N)) :=
  localPredictProgram (entryQuery entry) (incidentIndices entry) r accuracy Q

def GraphPredictionSuccess {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (h : HiddenOrder G) (r : ℕ) (s : LocalState N entry.arcs.card (localMistakeCap N)) : Prop :=
  Compatible s.known h.rank ∧
    ∃ p, s.status = .finished p ∧ RowAccurate h (relabelled entry p).arcs r

noncomputable def graphPredictionFailure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (h : HiddenOrder G) (r : ℕ) : Finset (LocalState N entry.arcs.card (localMistakeCap N)) := by
  classical
  exact univ.filter (fun s => ¬GraphPredictionSuccess entry h r s)

theorem graphPredictProgram_failure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (h : HiddenOrder G) (r accuracy : ℕ) (hr : 0 < r) (ha : 0 < accuracy)
    (Q : Finset (Fin N × Fin N)) (hQ : Compatible Q h.rank) :
    eventProbability ((graphPredictProgram entry r accuracy Q).law (fun q => q.answer h))
      (graphPredictionFailure entry h r) ≤ (accuracy : ℝ)⁻¹ := by
  classical
  apply (eventProbability_mono_support _
    (B := localFailureEvent (entryQuery entry) (incidentIndices entry) h r) ?_).trans
    (localPredictProgram_failure (entryQuery entry) (incidentIndices entry) h r accuracy hr ha Q hQ)
  intro s _ hs
  simp only [graphPredictionFailure, localFailureEvent, mem_filter, mem_univ, true_and] at hs ⊢
  intro hgood
  exact hs ⟨hgood.1, localSuccess_row_accurate entry h r s hgood⟩

theorem graphPredictProgram_queries {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (r C : ℕ) (hn : 0 < N) (hr : 0 < r) (Q : Finset (Fin N × Fin N)) :
    (graphPredictProgram entry r ((N + 1) ^ C) Q).queryCount ≤
      60 * (C + 6) * N * r * (Nat.clog 2 (N + 1)) ^ 2 :=
  localPredictProgram_logarithmic_queries (entryQuery entry) (incidentIndices entry) r C hn hr Q

/-- This discharges the row-accuracy premise of the already checked bucket
algorithm for the concrete orientation returned by a successful learner. -/
theorem graphPrediction_bucket_failure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (h : HiddenOrder G) (s : LocalState N entry.arcs.card (localMistakeCap N))
    (p : PairPrediction N) (hp : s.status = .finished p)
    (hs : GraphPredictionSuccess entry h (learnerParameter N entry.arcs.card) s)
    (P : Finset (Fin N × Fin N)) (i j accuracy : ℕ)
    (hn : 0 < N) (hm : 0 < entry.arcs.card) (ha : 0 < accuracy)
    (hsub : P ⊆ edgeBucket (relabelled entry p).arcs i j) :
    eventProbability ((degreeProcessBucket (relabelled entry p) P s.known i j accuracy).law (fun q => q.answer h))
      (bucketFailureEvent h P (bucketThreshold N entry.arcs.card i j) (2 * (2 ^ i + 2 ^ j))) ≤
      (accuracy : ℝ)⁻¹ := by
  obtain ⟨hQ, q, hq, hacc⟩ := hs
  have heq : q = p := by rw [hp] at hq; exact (LocalStatus.finished.inj hq).symm
  subst q
  have hb := degreeProcessBucket_failure (relabelled entry p) P s.known i j accuracy h hn
    (by simpa [relabelled_card] using hm) ha (by simpa [relabelled_card] using hacc) hsub hQ
  simpa [relabelled_card] using hb

end GeneralizedSorting
