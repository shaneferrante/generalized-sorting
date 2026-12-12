import GeneralizedSorting.BucketSweep
import GeneralizedSorting.RoundCost

/-! Canonical complete sequential bucket sweep. Its schedule is public; only
answer knowledge is adaptive. Guarantees concern the actual composed program.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

abbrev BucketIndex (N : ℕ) := Fin (Nat.clog 2 (2 * N) + 1) × Fin (Nat.clog 2 (2 * N) + 1)

def bucketJob {N : ℕ} (ij : BucketIndex N) : ℕ × ℕ := (ij.1.val, ij.2.val)

def allBucketsProgram {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (accuracy : ℕ) (Q : Finset (Fin N × Fin N)) : QueryProgram G (BucketSweepState N (BucketIndex N)) :=
  bucketSweepRun entry bucketJob accuracy (allPairs (Nat.clog 2 (2 * N) + 1)) (sweepInitial Q)

@[simp] theorem allPairs_toFinset (K : ℕ) : (allPairs K).toFinset = univ := by
  ext e; simp

@[simp] theorem allPairs_length (K : ℕ) : (allPairs K).length = K ^ 2 := by
  simp [allPairs, List.length_flatMap, pow_two]

theorem allPairs_weight_sum {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℕ → ℕ → M) :
    ((allPairs K).map (fun ij => f ij.1.val ij.2.val)).sum =
      ∑ i ∈ range K, ∑ j ∈ range K, f i j := by
  rw [← List.sum_toFinset _ (allPairs_nodup K), allPairs_toFinset]
  rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_eq_sum_range]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range K, f i j) K

theorem allBucketsProgram_failure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (accuracy : ℕ) (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G)
    (hn : 0 < N) (hm : 0 < entry.arcs.card) (ha : 0 < accuracy)
    (hacc : RowAccurate h entry.arcs (learnerParameter N entry.arcs.card)) (hQ : Compatible Q h.rank) :
    eventProbability ((allBucketsProgram entry accuracy Q).law (fun q => q.answer h))
      (sweepBadStates entry bucketJob h univ) ≤ ((degreeIndices N).card : ℝ) ^ 2 / accuracy := by
  have hs : SweepGood entry (@bucketJob N) h ∅ (sweepInitial Q) := ⟨hQ, by simp⟩
  have hb := bucketSweepRun_failure entry bucketJob h ∅ (sweepInitial Q) hs
    (allPairs (Nat.clog 2 (2 * N) + 1)) accuracy hn hm ha hacc
  simpa [allBucketsProgram, degreeIndices] using hb

theorem allBucketsProgram_support {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (accuracy : ℕ) (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G) (hQ : Compatible Q h.rank)
    (out : BucketSweepState N (BucketIndex N))
    (ho : out ∈ ((allBucketsProgram entry accuracy Q).law (fun q => q.answer h)).support) :
    Q ⊆ out.known ∧ Compatible out.known h.rank ∧ SweepStoredKnown out :=
  bucketSweepRun_support entry bucketJob accuracy _ h (sweepInitial Q) hQ
    (sweepInitial_stored Q) out ho

theorem allBucketsProgram_queries {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (C : ℕ) (Q : Finset (Fin N × Fin N)) (hn : 0 < N) (hm : 0 < entry.arcs.card) :
    ((allBucketsProgram entry ((N + 1) ^ C) Q).queryCount : ℝ) ≤
      (2 ^ 24 * (N : ℝ) ^ 3 / entry.arcs.card + 16 * N * (degreeIndices N).card) *
        (2 * (C + 3) * (Nat.clog 2 (N + 1) : ℝ) + 1) := by
  have hb := bucketSweepRun_queries entry (@bucketJob N) C
    (allPairs (Nat.clog 2 (2 * N) + 1)) (sweepInitial Q)
  simp only [bucketJob] at hb
  rw [allPairs_weight_sum _ (fun i j =>
    (2 * (edgeBucket entry.arcs i j).card / bucketThreshold N entry.arcs.card i j + 1) *
      (2 ^ i + 2 ^ j) * (2 * (C + 3) * Nat.clog 2 (N + 1) + 1))] at hb
  have hbR : ((allBucketsProgram entry ((N + 1) ^ C) Q).queryCount : ℝ) ≤
      ∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N,
        (((2 * (edgeBucket entry.arcs i j).card / bucketThreshold N entry.arcs.card i j + 1 : ℕ) : ℝ) *
          ((2 : ℝ) ^ i + (2 : ℝ) ^ j) * (2 * (C + 3) * (Nat.clog 2 (N + 1) : ℝ) + 1)) := by
    exact_mod_cast hb
  simp_rw [← sum_mul] at hbR
  exact hbR.trans (mul_le_mul_of_nonneg_right (global_bucket_phase_weight entry.arcs hn hm) (by positivity))

theorem allBucketsProgram_queries_simple {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (C : ℕ) (Q : Finset (Fin N × Fin N)) (hn : 0 < N) (hm : 0 < entry.arcs.card) :
    ((allBucketsProgram entry ((N + 1) ^ C) Q).queryCount : ℝ) ≤
      (2 ^ 24 + 48) * (2 * C + 7) * ((N : ℝ) ^ 3 / entry.arcs.card) *
        (Nat.clog 2 (N + 1) : ℝ) ^ 2 :=
  (allBucketsProgram_queries entry C Q hn hm).trans (bucket_query_scale_le entry.arcs C hn hm)

end GeneralizedSorting
