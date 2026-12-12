import GeneralizedSorting.BucketAccuracy

/-! Complete per-bucket guarantee, conditional only on the explicit fixed-row
accuracy input and entry degree bounds. No test, certification or bucket oracle
is assumed. Connecting LocalPredict's relabelled arcs to RowAccurate remains a
separate interface obligation for the full sorting algorithm.
-/

namespace GeneralizedSorting

open Finset

def BucketSuccess {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (P : Finset (Fin N × Fin N)) (T R : ℕ) (s : BucketState N) : Prop :=
  BucketInvariant h P T s ∧ s.status = .finished ∧ R * (arcErrors h s.core).card ≤ 2 * s.core.card

noncomputable def bucketFailureEvent {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (P : Finset (Fin N × Fin N)) (T R : ℕ) : Finset (BucketState N) := by
  classical
  exact univ.filter (fun s => ¬BucketSuccess h P T R s)

theorem processBucketProgram_failure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (T R confidence Du Dv r : ℕ) (h : HiddenOrder G)
    (hpos : 0 < T) (hR : 0 < R) (hc : 0 < confidence) (hr : 0 < r)
    (hacc : RowAccurate h entry.arcs r) (hT : 4 * Du * Dv ≤ r * T) (hinit : P ⊆ entry.arcs)
    (hdegree : ∀ e ∈ P, arcDegree entry.arcs e.1 ≤ Du ∧ arcDegree entry.arcs e.2 ≤ Dv)
    (hQ : Compatible Q h.rank) :
    eventProbability ((processBucketProgram entry P Q T R confidence Du Dv).law (fun q => q.answer h))
      (bucketFailureEvent h P T R) ≤ ((2 * P.card / T + 1 : ℕ) : ℝ) / confidence := by
  classical
  apply (eventProbability_mono_support _ (B := bucketErrorEvent h R) ?_).trans
    (processBucketProgram_error entry P Q T R confidence Du Dv h hinit hQ hR hc)
  intro out ho hbad
  have hinv := (processBucketProgram_support_invariant entry P Q T R confidence Du Dv h hQ out ho).2
  have hfinish := processBucketProgram_finished entry P Q T R confidence Du Dv r h hpos hr hacc hT hinit hdegree hQ out ho
  simpa [bucketFailureEvent, BucketSuccess, bucketErrorEvent, hinv, hfinish, not_le] using hbad

def bucketConfidence (m T accuracy : ℕ) : ℕ := (2 * m / T + 1) * accuracy

def processBucket {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (T R accuracy Du Dv : ℕ) : QueryProgram G (BucketState N) :=
  processBucketProgram entry P Q T R (bucketConfidence P.card T accuracy) Du Dv

theorem processBucket_failure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (T R accuracy Du Dv r : ℕ) (h : HiddenOrder G)
    (hpos : 0 < T) (hR : 0 < R) (ha : 0 < accuracy) (hr : 0 < r)
    (hacc : RowAccurate h entry.arcs r) (hT : 4 * Du * Dv ≤ r * T) (hinit : P ⊆ entry.arcs)
    (hdegree : ∀ e ∈ P, arcDegree entry.arcs e.1 ≤ Du ∧ arcDegree entry.arcs e.2 ≤ Dv)
    (hQ : Compatible Q h.rank) :
    eventProbability ((processBucket entry P Q T R accuracy Du Dv).law (fun q => q.answer h))
      (bucketFailureEvent h P T R) ≤ (accuracy : ℝ)⁻¹ := by
  have hc : 0 < bucketConfidence P.card T accuracy := by unfold bucketConfidence; positivity
  have hb := processBucketProgram_failure entry P Q T R (bucketConfidence P.card T accuracy) Du Dv r h
    hpos hR hc hr hacc hT hinit hdegree hQ
  apply hb.trans_eq
  have hf : (0 : ℝ) < (2 * P.card / T + 1 : ℕ) := by positivity
  have haR : (0 : ℝ) < accuracy := by exact_mod_cast ha
  simp only [bucketConfidence, Nat.cast_mul]
  field_simp

theorem processBucket_queries {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (T R accuracy Du Dv : ℕ) :
    (processBucket entry P Q T R accuracy Du Dv).queryCount ≤
      (2 * P.card / T + 1) * (R * Nat.clog 2 (bucketConfidence P.card T accuracy) + Du + Dv) :=
  processBucketProgram_queries entry P Q T R _ Du Dv

theorem processBucket_bits {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (T R accuracy Du Dv : ℕ) :
    (processBucket entry P Q T R accuracy Du Dv).bitCount ≤
      (2 * P.card / T + 1) * (R ^ 2 * bucketConfidence P.card T accuracy * entry.arcs.card) :=
  processBucketProgram_bits entry P Q T R _ Du Dv

end GeneralizedSorting
