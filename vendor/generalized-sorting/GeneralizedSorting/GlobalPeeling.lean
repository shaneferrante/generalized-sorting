import GeneralizedSorting.DyadicSums
import GeneralizedSorting.PeelingBound
import Mathlib.Algebra.Order.Chebyshev

/-! Sum the quantitative bucket bounds, with all numerical premises explicit.
The degree partition and algorithm must supply these premises in the final proof.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

theorem square_rpow_third (x : ℝ) (hx : 0 ≤ x) :
    (x ^ 2) ^ (1 / 3 : ℝ) = x ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem cubic_bucket_factor (B C x y r : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 < r) :
    (128 * B * C * x ^ 2 * y ^ 2 / r) ^ (1 / 3 : ℝ) =
      (128 / r) ^ (1 / 3 : ℝ) *
        (B ^ (1 / 3 : ℝ) * x ^ (2 / 3 : ℝ)) *
        (C ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ)) := by
  have hbase : 128 * B * C * x ^ 2 * y ^ 2 / r =
      (128 / r) * (B * x ^ 2) * (C * y ^ 2) := by ring
  rw [hbase, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity : 0 ≤ 128 / r) (by positivity),
    Real.mul_rpow hB (sq_nonneg x), Real.mul_rpow hC (sq_nonneg y),
    square_rpow_third x hx, square_rpow_third y hy]

theorem cubic_product_quarter (n m S : ℝ) (hn : 0 < n) (hm : 0 < m)
    (hS0 : 0 ≤ S) (hS : S ≤ 4 * (n * m) ^ (1 / 3 : ℝ)) :
    (128 / (2 ^ 25 * n ^ 2 / m)) ^ (1 / 3 : ℝ) * S ^ 2 ≤ m / 4 := by
  let r := 2 ^ 25 * n ^ 2 / m
  have hr : 0 < r := by dsimp [r]; positivity
  have hroot : ((n * m) ^ (1 / 3 : ℝ)) ^ 3 = n * m := by
    simpa using Real.rpow_inv_natCast_pow (by positivity : 0 ≤ n * m)
      (by decide : (3 : ℕ) ≠ 0)
  have hS3 := pow_le_pow_left₀ hS0 hS 3
  rw [mul_pow, hroot] at hS3
  norm_num at hS3
  have hS6 := pow_le_pow_left₀ (pow_nonneg hS0 3) hS3 2
  have hc : ((128 / r) ^ (1 / 3 : ℝ)) ^ 3 = 128 / r := by
    simpa using Real.rpow_inv_natCast_pow (by positivity : 0 ≤ 128 / r)
      (by decide : (3 : ℕ) ≠ 0)
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  change ((128 / r) ^ (1 / 3 : ℝ) * S ^ 2) ^ 3 ≤ (m / 4) ^ 3
  calc
    _ = (128 / r) * (S ^ 3) ^ 2 := by rw [mul_pow, hc]; ring
    _ ≤ (128 / r) * (64 * (n * m)) ^ 2 :=
      mul_le_mul_of_nonneg_left hS6 (by positivity)
    _ = (m / 4) ^ 3 := by
      dsimp [r]
      field_simp
      ring

theorem cubic_bucket_sum_quarter (s : Finset ℕ) (mass : ℕ → ℝ) (n m : ℝ)
    (hn : 0 < n) (hm : 0 < m) (hmass : ∀ i ∈ s, 0 ≤ mass i)
    (hcount : (∑ i ∈ s, mass i) ≤ n)
    (hdegree : (∑ i ∈ s, (2 : ℝ) ^ i * mass i) ≤ 4 * m) :
    (∑ i ∈ s, ∑ j ∈ s,
      (128 * (2 : ℝ) ^ i * (2 : ℝ) ^ j * (mass i) ^ 2 * (mass j) ^ 2 /
        (2 ^ 25 * n ^ 2 / m)) ^ (1 / 3 : ℝ)) ≤ m / 4 := by
  let r := 2 ^ 25 * n ^ 2 / m
  let weight := fun i => ((2 : ℝ) ^ i) ^ (1 / 3 : ℝ) * (mass i) ^ (2 / 3 : ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  have heq : (∑ i ∈ s, ∑ j ∈ s,
      (128 * (2 : ℝ) ^ i * (2 : ℝ) ^ j * (mass i) ^ 2 * (mass j) ^ 2 / r) ^ (1 / 3 : ℝ)) =
      (128 / r) ^ (1 / 3 : ℝ) * (∑ i ∈ s, weight i) ^ 2 := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, (128 / r) ^ (1 / 3 : ℝ) * weight i * weight j := by
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        exact cubic_bucket_factor _ _ _ _ _ (by positivity) (by positivity)
          (hmass i hi) (hmass j hj) hr
      _ = _ := by simp_rw [← mul_sum, ← sum_mul]; rw [← mul_sum]; ring
  change (∑ i ∈ s, ∑ j ∈ s,
    (128 * (2 : ℝ) ^ i * (2 : ℝ) ^ j * (mass i) ^ 2 * (mass j) ^ 2 / r) ^ (1 / 3 : ℝ)) ≤ _
  rw [heq]
  apply cubic_product_quarter n m _ hn hm
  · exact sum_nonneg (fun i hi => mul_nonneg (by positivity) (Real.rpow_nonneg (hmass i hi) _))
  · exact dyadic_degree_sum s mass n m hn hm hmass hcount hdegree

theorem additive_bucket_sum_bound {ι : Type*} (s : Finset ι) (mass : ι → ℝ) (n : ℝ)
    (hn : 0 ≤ n) (hmass : ∀ i ∈ s, 0 ≤ mass i) (hcount : (∑ i ∈ s, mass i) ≤ n) :
    (∑ i ∈ s, ∑ j ∈ s, 2 * (mass i * Real.sqrt (mass j) + mass j * Real.sqrt (mass i))) ≤
      4 * n * Real.sqrt ((s.card : ℝ) * n) := by
  have hQ0 : 0 ≤ ∑ i ∈ s, mass i := sum_nonneg hmass
  have hR0 : 0 ≤ ∑ i ∈ s, Real.sqrt (mass i) := sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have hc := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => Real.sqrt (mass i))
  have hsq : (∑ i ∈ s, Real.sqrt (mass i) ^ 2) = ∑ i ∈ s, mass i := by
    apply sum_congr rfl
    exact fun i hi => Real.sq_sqrt (hmass i hi)
  rw [hsq] at hc
  have hR : (∑ i ∈ s, Real.sqrt (mass i)) ≤ Real.sqrt ((s.card : ℝ) * n) :=
    Real.le_sqrt_of_sq_le (hc.trans (mul_le_mul_of_nonneg_left hcount (by positivity)))
  have heq : (∑ i ∈ s, ∑ j ∈ s,
      2 * (mass i * Real.sqrt (mass j) + mass j * Real.sqrt (mass i))) =
      4 * (∑ i ∈ s, mass i) * (∑ i ∈ s, Real.sqrt (mass i)) := by
    simp_rw [mul_add, sum_add_distrib, ← mul_sum, ← sum_mul]
    rw [← mul_sum]
    ring
  rw [heq]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hcount (by norm_num)) hR hR0 (by positivity)

/-- Numerical global halving from the actual per-bucket formula. Degree-sum
and density premises are explicit interfaces for the final Reduce algorithm. -/
theorem global_peeling_halving (s : Finset ℕ) (mass : ℕ → ℝ)
    (peeled : ℕ → ℕ → ℝ) (n m : ℝ) (hn : 0 < n) (hm : 0 < m)
    (hmass : ∀ i ∈ s, 0 ≤ mass i)
    (hcount : (∑ i ∈ s, mass i) ≤ n)
    (hdegree : (∑ i ∈ s, (2 : ℝ) ^ i * mass i) ≤ 4 * m)
    (hdense : 16 * n * Real.sqrt ((s.card : ℝ) * n) ≤ m)
    (hbucket : ∀ i ∈ s, ∀ j ∈ s, peeled i j ≤
      (128 * (2 : ℝ) ^ i * (2 : ℝ) ^ j * (mass i) ^ 2 * (mass j) ^ 2 /
        (2 ^ 25 * n ^ 2 / m)) ^ (1 / 3 : ℝ) +
      2 * (mass i * Real.sqrt (mass j) + mass j * Real.sqrt (mass i))) :
    (∑ i ∈ s, ∑ j ∈ s, peeled i j) ≤ m / 2 := by
  have hsum := sum_le_sum (fun i hi => sum_le_sum (fun j hj => hbucket i hi j hj))
  simp_rw [sum_add_distrib] at hsum
  have hcubic := cubic_bucket_sum_quarter s mass n m hn hm hmass hcount hdegree
  have hadd := additive_bucket_sum_bound s mass n hn.le hmass hcount
  nlinarith

/-- Apply the global numerical estimate to a family of actual peeling calls.
Only the vertex partition/degree and density premises remain as interfaces. -/
theorem peel_family_halving {N : ℕ} (s : Finset ℕ)
    (parts : ℕ → Finset (Fin N)) (buckets : ℕ → ℕ → Finset (Fin N × Fin N))
    (m : ℝ) (hn : 0 < N) (hm : 0 < m)
    (hcount : (∑ i ∈ s, ((parts i).card : ℝ)) ≤ N)
    (hdegree : (∑ i ∈ s, (2 : ℝ) ^ i * (parts i).card) ≤ 4 * m)
    (hdense : 16 * (N : ℝ) * Real.sqrt ((s.card : ℝ) * N) ≤ m)
    (hsupport : ∀ i ∈ s, ∀ j ∈ s, ∀ e ∈ buckets i j,
      e.1 ∈ parts i ∧ e.2 ∈ parts j) :
    (∑ i ∈ s, ∑ j ∈ s,
      ((peel (buckets i j) ⌈4 * (2 : ℝ) ^ i * (2 : ℝ) ^ j /
        (2 ^ 25 * (N : ℝ) ^ 2 / m)⌉₊).2.card : ℝ)) ≤ m / 2 := by
  have hnR : (0 : ℝ) < N := by exact_mod_cast hn
  have hr : (0 : ℝ) < 2 ^ 25 * (N : ℝ) ^ 2 / m := by positivity
  apply global_peeling_halving s (fun i => ((parts i).card : ℝ)) _ N m hnR hm
    (fun _ _ => by positivity) hcount hdegree hdense
  intro i hi j hj
  have hb := peel_bucket_size_bound (parts i) (parts j) (buckets i j)
    (4 * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (2 ^ 25 * (N : ℝ) ^ 2 / m))
    (by positivity) (hsupport i hi j hj)
  convert hb using 1
  congr 2
  ring

end GeneralizedSorting
