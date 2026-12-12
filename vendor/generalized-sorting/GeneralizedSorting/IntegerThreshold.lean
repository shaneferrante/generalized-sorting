import GeneralizedSorting.DegreeBuckets
import Mathlib.Algebra.Order.Floor.Div

/-! Integer-only construction of the peeling threshold. Real ceilings occur
only in the specification and are proved equal to executable natural division.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

theorem nat_ceil_real_div (a b : ℕ) (hb : 0 < b) :
    ⌈(a : ℝ) / b⌉₊ = a ⌈/⌉ b := by
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.ceil_le, ceilDiv_le_iff_le_mul hb,
    div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  norm_cast
  rw [mul_comm]

def bucketThreshold (N m i j : ℕ) : ℕ :=
  (2 ^ i * 2 ^ j * m) ⌈/⌉ (2 ^ 23 * N ^ 2)

theorem bucketThreshold_eq_real (N m i j : ℕ) (hn : 0 < N) (hm : 0 < m) :
    bucketThreshold N m i j =
      ⌈4 * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (2 ^ 25 * (N : ℝ) ^ 2 / m)⌉₊ := by
  have heq : 4 * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (2 ^ 25 * (N : ℝ) ^ 2 / m) =
      ((2 ^ i * 2 ^ j * m : ℕ) : ℝ) / ((2 ^ 23 * N ^ 2 : ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [heq, nat_ceil_real_div _ _ (by positivity)]
  rfl

/-- No real-valued operations are needed to choose these thresholds. -/
theorem integer_degree_peel_halving {N : ℕ} (P : Finset (Fin N × Fin N))
    (buckets : ℕ → ℕ → Finset (Fin N × Fin N))
    (hsub : ∀ i ∈ degreeIndices N, ∀ j ∈ degreeIndices N,
      buckets i j ⊆ edgeBucket P i j)
    (hn : 0 < N) (hm : 0 < P.card)
    (hdense : 16 * (N : ℝ) * Real.sqrt (((degreeIndices N).card : ℝ) * N) ≤ P.card) :
    (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N,
      ((peel (buckets i j) (bucketThreshold N P.card i j)).2.card : ℝ)) ≤
      (P.card : ℝ) / 2 := by
  simp_rw [bucketThreshold_eq_real N P.card _ _ hn hm]
  exact degree_peel_subsets_halving P buckets hsub hn hm hdense

end GeneralizedSorting
