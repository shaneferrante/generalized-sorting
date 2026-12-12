import GeneralizedSorting.BucketGuarantee

/-! Instantiate bucket processing with the actual fixed degree classes and
integer thresholds. The test block is twice the endpoint degree sum, yielding
at most |core|/(Du+Dv) retained errors on the success event.
-/

namespace GeneralizedSorting

open Finset

theorem bucketThreshold_positive (N m i j : ℕ) (hn : 0 < N) (hm : 0 < m) :
    0 < bucketThreshold N m i j := by
  have hb : 2 ^ i * 2 ^ j * m ≤ (2 ^ 23 * N ^ 2) * bucketThreshold N m i j :=
    (ceilDiv_le_iff_le_mul (by positivity : 0 < 2 ^ 23 * N ^ 2)).mp le_rfl
  have hp : 0 < 2 ^ i * 2 ^ j * m := by positivity
  nlinarith

def degreeProcessBucket {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (i j accuracy : ℕ) : QueryProgram G (BucketState N) :=
  processBucket entry P Q (bucketThreshold N entry.arcs.card i j)
    (2 * (2 ^ i + 2 ^ j)) accuracy (2 ^ i) (2 ^ j)

theorem degreeProcessBucket_failure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (i j accuracy : ℕ) (h : HiddenOrder G)
    (hn : 0 < N) (hm : 0 < entry.arcs.card) (ha : 0 < accuracy)
    (hacc : RowAccurate h entry.arcs (learnerParameter N entry.arcs.card))
    (hsub : P ⊆ edgeBucket entry.arcs i j) (hQ : Compatible Q h.rank) :
    eventProbability ((degreeProcessBucket entry P Q i j accuracy).law (fun q => q.answer h))
      (bucketFailureEvent h P (bucketThreshold N entry.arcs.card i j) (2 * (2 ^ i + 2 ^ j))) ≤
      (accuracy : ℝ)⁻¹ := by
  apply processBucket_failure entry P Q _ _ accuracy _ _ (learnerParameter N entry.arcs.card) h
    (bucketThreshold_positive N entry.arcs.card i j hn hm) (by positivity) ha
    (learnerParameter_positive N entry.arcs.card hn hm) hacc
    (learnerParameter_threshold N entry.arcs.card i j hn hm)
    (hsub.trans (filter_subset _ _)) _ hQ
  intro e he
  have hd := edgeBucket_support entry.arcs i j (hsub he)
  exact ⟨(degreeBucket_bounds hd.1).1, (degreeBucket_bounds hd.2).1⟩

theorem degreeBucket_success_error {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (P : Finset (Fin N × Fin N)) (T i j : ℕ) (s : BucketState N)
    (hs : BucketSuccess h P T (2 * (2 ^ i + 2 ^ j)) s) :
    (2 ^ i + 2 ^ j) * (arcErrors h s.core).card ≤ s.core.card := by
  have he := hs.2.2
  nlinarith

theorem degreeProcessBucket_queries {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (i j accuracy : ℕ) :
    (degreeProcessBucket entry P Q i j accuracy).queryCount ≤
      (2 * P.card / bucketThreshold N entry.arcs.card i j + 1) * (2 ^ i + 2 ^ j) *
        (2 * Nat.clog 2 (bucketConfidence P.card (bucketThreshold N entry.arcs.card i j) accuracy) + 1) := by
  apply (processBucket_queries entry P Q _ _ accuracy _ _).trans_eq
  ring

end GeneralizedSorting
