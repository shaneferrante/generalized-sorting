import GeneralizedSorting.BucketBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantitative per-bucket peeling bound

The threshold is a nonnegative real specification value. The executable routine
uses its natural ceiling; a peeled integer witness count is still strictly below
the original threshold. No additive rounding loss enters the cycle bound.
-/

namespace GeneralizedSorting

theorem small_side_density_bound (a b p : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hp : p ≤ a * b) :
    p ≤ 2 * (a * Real.sqrt b + b * Real.sqrt a) := by
  have haRoot : a ≤ Real.sqrt a := Real.le_sqrt_of_sq_le (by nlinarith)
  have hmul := mul_le_mul_of_nonneg_right haRoot hb0
  have hab : 0 ≤ a * Real.sqrt b := mul_nonneg ha0 (Real.sqrt_nonneg b)
  have hba : 0 ≤ b * Real.sqrt a := mul_nonneg hb0 (Real.sqrt_nonneg a)
  nlinarith

theorem bucket_edgeCount_le_product {n : ℕ} (L R : Finset (Fin n))
    (P : Finset (Fin n × Fin n)) (hsupport : ∀ e ∈ P, e.1 ∈ L ∧ e.2 ∈ R) :
    (P.card : ℝ) ≤ (L.card : ℝ) * R.card := by
  have hsub : P ⊆ L ×ˢ R := fun e he => Finset.mem_product.mpr (hsupport e he)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product] at hc
  exact_mod_cast hc

theorem bucket_size_dichotomy {n : ℕ} (L R : Finset (Fin n))
    (P : Finset (Fin n × Fin n)) (threshold : ℝ)
    (hsupport : ∀ e ∈ P, e.1 ∈ L ∧ e.2 ∈ R)
    (hcycles : Bipartite.fourCycleCount (bucketMatrix L R P) ≤ threshold * P.card) :
    (P.card : ℝ) ≤ 2 * ((L.card : ℝ) * Real.sqrt R.card + (R.card : ℝ) * Real.sqrt L.card) ∨
      (P.card : ℝ) ^ 3 ≤ 32 * threshold * (L.card : ℝ) ^ 2 * (R.card : ℝ) ^ 2 := by
  by_cases hd : (P.card : ℝ) ≤
      2 * ((L.card : ℝ) * Real.sqrt R.card + (R.card : ℝ) * Real.sqrt L.card)
  · exact Or.inl hd
  · right
    have hpmax := bucket_edgeCount_le_product L R P hsupport
    have ha : (2 : ℝ) ≤ L.card := by
      by_contra h
      have hn : L.card < 2 := by exact_mod_cast (lt_of_not_ge h)
      have hn1 : L.card ≤ 1 := by omega
      have hr1 : (L.card : ℝ) ≤ 1 := by exact_mod_cast hn1
      exact hd (small_side_density_bound _ _ _ (by positivity) hr1 (by positivity) hpmax)
    have hb : (2 : ℝ) ≤ R.card := by
      by_contra h
      have hn : R.card < 2 := by exact_mod_cast (lt_of_not_ge h)
      have hn1 : R.card ≤ 1 := by omega
      have hr1 : (R.card : ℝ) ≤ 1 := by exact_mod_cast hn1
      have hs := small_side_density_bound (R.card : ℝ) L.card P.card
        (by positivity) hr1 (by positivity) (by nlinarith [hpmax])
      apply hd
      nlinarith [hs]
    have hbase : (0 : ℝ) ≤
        2 * ((L.card : ℝ) * Real.sqrt R.card + (R.card : ℝ) * Real.sqrt L.card) := by positivity
    have hp : (0 : ℝ) < P.card := lt_of_le_of_lt hbase (lt_of_not_ge hd)
    have hdense : 2 * ((Fintype.card L : ℝ) * Real.sqrt (Fintype.card R) +
        (Fintype.card R : ℝ) * Real.sqrt (Fintype.card L)) ≤
        Bipartite.edgeCount (bucketMatrix L R P) := by
      rw [bucket_edgeCount L R P hsupport]
      simpa using (lt_of_not_ge hd).le
    have hlo := Bipartite.rectangular_supersaturation (bucketMatrix L R P)
      (by simpa using ha) (by simpa using hb) hdense
    rw [bucket_edgeCount L R P hsupport] at hlo
    simp only [Fintype.card_coe] at hlo
    have hden : (0 : ℝ) < 32 * (L.card : ℝ) ^ 2 * (R.card : ℝ) ^ 2 := by positivity
    have hfour := (div_le_iff₀ hden).mp (hlo.trans hcycles)
    have hmul : (P.card : ℝ) * (P.card : ℝ) ^ 3 ≤
        (P.card : ℝ) * (32 * threshold * (L.card : ℝ) ^ 2 * (R.card : ℝ) ^ 2) := by
      convert hfour using 1 <;> ring
    exact (mul_le_mul_iff_right₀ hp).mp hmul

theorem bucket_size_bound {n : ℕ} (L R : Finset (Fin n))
    (P : Finset (Fin n × Fin n)) (threshold : ℝ) (ht : 0 ≤ threshold)
    (hsupport : ∀ e ∈ P, e.1 ∈ L ∧ e.2 ∈ R)
    (hcycles : Bipartite.fourCycleCount (bucketMatrix L R P) ≤ threshold * P.card) :
    (P.card : ℝ) ≤ (32 * threshold * (L.card : ℝ) ^ 2 * (R.card : ℝ) ^ 2) ^ (1 / 3 : ℝ) +
      2 * ((L.card : ℝ) * Real.sqrt R.card + (R.card : ℝ) * Real.sqrt L.card) := by
  have hx : 0 ≤ 32 * threshold * (L.card : ℝ) ^ 2 * (R.card : ℝ) ^ 2 := by positivity
  have hroot : 0 ≤ (32 * threshold * (L.card : ℝ) ^ 2 * (R.card : ℝ) ^ 2) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg hx _
  rcases bucket_size_dichotomy L R P threshold hsupport hcycles with hs | hc
  · linarith
  · have hcube : ((32 * threshold * (L.card : ℝ) ^ 2 * (R.card : ℝ) ^ 2) ^
        (1 / 3 : ℝ)) ^ 3 = 32 * threshold * (L.card : ℝ) ^ 2 * (R.card : ℝ) ^ 2 := by
      simpa using Real.rpow_inv_natCast_pow hx (by decide : (3 : ℕ) ≠ 0)
    have hle := le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) hroot (hc.trans_eq hcube.symm)
    have hbase : (0 : ℝ) ≤
        2 * ((L.card : ℝ) * Real.sqrt R.card + (R.card : ℝ) * Real.sqrt L.card) := by positivity
    linarith

/-- Quantitative bound on the actual executable routine's peeled output,
including empty/singleton buckets and arbitrary nonnegative real thresholds. -/
theorem peel_bucket_size_bound {n : ℕ} (L R : Finset (Fin n))
    (P : Finset (Fin n × Fin n)) (threshold : ℝ) (ht : 0 ≤ threshold)
    (hsupport : ∀ e ∈ P, e.1 ∈ L ∧ e.2 ∈ R) :
    ((peel P ⌈threshold⌉₊).2.card : ℝ) ≤
      (32 * threshold * (L.card : ℝ) ^ 2 * (R.card : ℝ) ^ 2) ^ (1 / 3 : ℝ) +
      2 * ((L.card : ℝ) * Real.sqrt R.card + (R.card : ℝ) * Real.sqrt L.card) := by
  have hsub : (peel P ⌈threshold⌉₊).2 ⊆ P := by
    intro e he
    have hu := Finset.mem_union_right (peel P ⌈threshold⌉₊).1 he
    rw [peel_partition] at hu
    exact hu
  apply bucket_size_bound L R _ threshold ht
  · exact fun e he => hsupport e (hsub he)
  · exact (bucket_fourCycleCount_le L R _).trans (peel_fourCycleCount_bound P threshold ht)

end GeneralizedSorting
