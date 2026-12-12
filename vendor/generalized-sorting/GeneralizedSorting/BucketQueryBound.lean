import GeneralizedSorting.BucketCost

/-! Confidence logarithms and the global query bound for actual degree bucket
programs. Their input knowledge can vary arbitrarily between buckets.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

theorem bucketConfidence_pow_le {N : ℕ} (P : Finset (Fin N × Fin N)) (T C : ℕ) :
    bucketConfidence P.card T ((N + 1) ^ C) ≤ (N + 1) ^ (C + 3) := by
  have hm := arcSet_card_le_square P
  have hd := Nat.div_le_self (2 * P.card) T
  have hF : 2 * P.card / T + 1 ≤ (N + 1) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3)]
  unfold bucketConfidence
  apply (Nat.mul_le_mul_right ((N + 1) ^ C) hF).trans_eq
  rw [← pow_add, Nat.add_comm 3 C]

theorem bucketConfidence_clog_le {N : ℕ} (P : Finset (Fin N × Fin N)) (T C : ℕ) :
    Nat.clog 2 (bucketConfidence P.card T ((N + 1) ^ C)) ≤ (C + 3) * Nat.clog 2 (N + 1) := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  apply (bucketConfidence_pow_le P T C).trans
  have hp := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (N + 1)) (C + 3)
  simpa [← pow_mul, Nat.mul_comm] using hp

theorem degreeProcessBucket_log_queries {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (i j C : ℕ) :
    (degreeProcessBucket entry P Q i j ((N + 1) ^ C)).queryCount ≤
      (2 * P.card / bucketThreshold N entry.arcs.card i j + 1) * (2 ^ i + 2 ^ j) *
        (2 * (C + 3) * Nat.clog 2 (N + 1) + 1) := by
  apply (degreeProcessBucket_queries entry P Q i j _).trans
  apply Nat.mul_le_mul_left
  have h := bucketConfidence_clog_le P (bucketThreshold N entry.arcs.card i j) C
  nlinarith

theorem global_bucket_queries {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (Q : ℕ → ℕ → Finset (Fin N × Fin N)) (C : ℕ) (hn : 0 < N) (hm : 0 < entry.arcs.card) :
    (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N,
      ((degreeProcessBucket entry (edgeBucket entry.arcs i j) (Q i j) i j ((N + 1) ^ C)).queryCount : ℝ)) ≤
      (2 ^ 24 * (N : ℝ) ^ 3 / entry.arcs.card + 16 * N * (degreeIndices N).card) *
        (2 * (C + 3) * (Nat.clog 2 (N + 1) : ℝ) + 1) := by
  have hle : (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N,
      ((degreeProcessBucket entry (edgeBucket entry.arcs i j) (Q i j) i j ((N + 1) ^ C)).queryCount : ℝ)) ≤
    ∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N,
      (((2 * (edgeBucket entry.arcs i j).card / bucketThreshold N entry.arcs.card i j + 1 : ℕ) : ℝ) *
        ((2 : ℝ) ^ i + (2 : ℝ) ^ j) * (2 * (C + 3) * (Nat.clog 2 (N + 1) : ℝ) + 1)) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    exact_mod_cast degreeProcessBucket_log_queries entry (edgeBucket entry.arcs i j) (Q i j) i j C
  simp_rw [← sum_mul] at hle
  apply hle.trans
  exact mul_le_mul_of_nonneg_right (global_bucket_phase_weight entry.arcs hn hm) (by positivity)

end GeneralizedSorting
