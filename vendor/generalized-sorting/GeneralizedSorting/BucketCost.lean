import GeneralizedSorting.BucketSums

/-! Global cost of the actual capped bucket phases, with all natural ceilings
and final clean phases included. Real arithmetic is confined to the analysis.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

theorem sum_two_powers (K : ℕ) : (∑ i ∈ range K, (2 : ℝ) ^ i) + 1 = 2 ^ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_range_succ, pow_succ]; linarith

theorem degree_scale_sum {N : ℕ} (hn : 0 < N) :
    (∑ i ∈ degreeIndices N, (2 : ℝ) ^ i) ≤ 8 * N := by
  have hp : 2 ^ Nat.clog 2 (2 * N) ≤ 4 * N := by
    have h := pow_clog_le_twice (by omega : 0 < 2 * N)
    omega
  have hpR : (2 : ℝ) ^ Nat.clog 2 (2 * N) ≤ 4 * N := by exact_mod_cast hp
  have hs := sum_two_powers (Nat.clog 2 (2 * N) + 1)
  rw [pow_succ] at hs
  change (∑ i ∈ range (Nat.clog 2 (2 * N) + 1), (2 : ℝ) ^ i) ≤ _
  linarith

theorem degree_pair_scale_sum {N : ℕ} (hn : 0 < N) :
    (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N, ((2 : ℝ) ^ i + (2 : ℝ) ^ j)) ≤
      16 * N * (degreeIndices N).card := by
  have he : (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N, ((2 : ℝ) ^ i + (2 : ℝ) ^ j)) =
      2 * (degreeIndices N).card * (∑ i ∈ degreeIndices N, (2 : ℝ) ^ i) := by
    simp_rw [sum_add_distrib]
    simp [← mul_sum]
    ring
  rw [he]
  have hm := mul_le_mul_of_nonneg_left (degree_scale_sum hn)
    (show (0 : ℝ) ≤ 2 * (degreeIndices N).card by positivity)
  nlinarith

theorem bucket_phase_weight (N m b i j : ℕ) (hn : 0 < N) (hm : 0 < m) :
    ((2 * b / bucketThreshold N m i j + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ i + (2 : ℝ) ^ j) ≤
      (2 ^ 24 * (N : ℝ) ^ 2 / m) * b * (((2 : ℝ) ^ i)⁻¹ + ((2 : ℝ) ^ j)⁻¹) +
        ((2 : ℝ) ^ i + (2 : ℝ) ^ j) := by
  let T := bucketThreshold N m i j
  let k := 2 * b / T
  have ht : 2 ^ i * 2 ^ j * m ≤ (2 ^ 23 * N ^ 2) * T :=
    (ceilDiv_le_iff_le_mul (by positivity : 0 < 2 ^ 23 * N ^ 2)).mp le_rfl
  have hk : k * T ≤ 2 * b := Nat.div_mul_le_self _ _
  have h1 := Nat.mul_le_mul_left k ht
  have h2 := Nat.mul_le_mul_right (2 ^ 23 * N ^ 2) hk
  have hnum : k * (2 ^ i * 2 ^ j * m) ≤ 2 * b * (2 ^ 23 * N ^ 2) := by nlinarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (k : ℝ) ≤ (2 * b * (2 ^ 23 * (N : ℝ) ^ 2)) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j * m) := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast hnum
  have hw := mul_le_mul_of_nonneg_right hkR (show (0 : ℝ) ≤ (2 : ℝ) ^ i + (2 : ℝ) ^ j by positivity)
  have heq : (2 * b * (2 ^ 23 * (N : ℝ) ^ 2)) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j * m) *
      ((2 : ℝ) ^ i + (2 : ℝ) ^ j) =
      (2 ^ 24 * (N : ℝ) ^ 2 / m) * b * (((2 : ℝ) ^ i)⁻¹ + ((2 : ℝ) ^ j)⁻¹) := by
    field_simp
    ring
  rw [heq] at hw
  change ((k + 1 : ℕ) : ℝ) * _ ≤ _
  push_cast
  nlinarith

theorem global_bucket_phase_weight {N : ℕ} (P : Finset (Fin N × Fin N))
    (hn : 0 < N) (hm : 0 < P.card) :
    (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N,
      ((2 * (edgeBucket P i j).card / bucketThreshold N P.card i j + 1 : ℕ) : ℝ) *
        ((2 : ℝ) ^ i + (2 : ℝ) ^ j)) ≤
      2 ^ 24 * (N : ℝ) ^ 3 / P.card + 16 * N * (degreeIndices N).card := by
  let A : ℝ := 2 ^ 24 * (N : ℝ) ^ 2 / P.card
  have hs := sum_le_sum (fun i (_hi : i ∈ degreeIndices N) =>
    sum_le_sum (fun j (_hj : j ∈ degreeIndices N) =>
      bucket_phase_weight N P.card (edgeBucket P i j).card i j hn hm))
  have heq : (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N,
      (A * (edgeBucket P i j).card * (((2 : ℝ) ^ i)⁻¹ + ((2 : ℝ) ^ j)⁻¹) +
      ((2 : ℝ) ^ i + (2 : ℝ) ^ j))) =
      A * (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N,
        (((edgeBucket P i j).card : ℝ) * ((2 : ℝ) ^ i)⁻¹ +
        ((edgeBucket P i j).card : ℝ) * ((2 : ℝ) ^ j)⁻¹)) +
      (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N, ((2 : ℝ) ^ i + (2 : ℝ) ^ j)) := by
    simp only [mul_add, sum_add_distrib, mul_sum, mul_assoc]
  have hi := mul_le_mul_of_nonneg_left (degreeBucket_inverse_sum P) (show 0 ≤ A by dsimp [A]; positivity)
  have hd := degree_pair_scale_sum hn
  change _ ≤ (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N,
    (A * (edgeBucket P i j).card * (((2 : ℝ) ^ i)⁻¹ + ((2 : ℝ) ^ j)⁻¹) + _)) at hs
  rw [heq] at hs
  have hA : A * N = 2 ^ 24 * (N : ℝ) ^ 3 / P.card := by dsimp [A]; ring
  nlinarith

end GeneralizedSorting
