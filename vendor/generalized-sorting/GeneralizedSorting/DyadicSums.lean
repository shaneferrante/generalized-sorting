import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Finite dyadic summation without a logarithmic loss. -/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

theorem holder_one_third {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∑ i ∈ s, (x i) ^ (1 / 3 : ℝ) * (y i) ^ (2 / 3 : ℝ)) ≤
      (∑ i ∈ s, x i) ^ (1 / 3 : ℝ) * (∑ i ∈ s, y i) ^ (2 / 3 : ℝ) := by
  have hpq : Real.HolderConjugate 3 (3 / 2) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq
    (f := fun i => (x i) ^ (1 / 3 : ℝ)) (g := fun i => (y i) ^ (2 / 3 : ℝ))
    (fun i hi => Real.rpow_nonneg (hx i hi) _) (fun i hi => Real.rpow_nonneg (hy i hi) _)
  have hX : (∑ i ∈ s, ((x i) ^ (1 / 3 : ℝ)) ^ (3 : ℝ)) = ∑ i ∈ s, x i := by
    apply sum_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hx i hi)]
    norm_num
  have hY : (∑ i ∈ s, ((y i) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) = ∑ i ∈ s, y i := by
    apply sum_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hy i hi)]
    norm_num
  rw [hX, hY] at h
  norm_num at h ⊢
  exact h

theorem holder_one_third_cubed {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∑ i ∈ s, (x i) ^ (1 / 3 : ℝ) * (y i) ^ (2 / 3 : ℝ)) ^ 3 ≤
      (∑ i ∈ s, x i) * (∑ i ∈ s, y i) ^ 2 := by
  have hs : 0 ≤ ∑ i ∈ s, (x i) ^ (1 / 3 : ℝ) * (y i) ^ (2 / 3 : ℝ) :=
    sum_nonneg (fun i hi => mul_nonneg (Real.rpow_nonneg (hx i hi) _) (Real.rpow_nonneg (hy i hi) _))
  have h := pow_le_pow_left₀ hs (holder_one_third s x y hx hy) 3
  have hxsum := sum_nonneg hx
  have hysum := sum_nonneg hy
  have hX : ((∑ i ∈ s, x i) ^ (1 / 3 : ℝ)) ^ 3 = ∑ i ∈ s, x i := by
    simpa using Real.rpow_inv_natCast_pow hxsum (by decide : (3 : ℕ) ≠ 0)
  have hY : ((∑ i ∈ s, y i) ^ (2 / 3 : ℝ)) ^ 3 = (∑ i ∈ s, y i) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hysum]
    norm_num
  rw [mul_pow, hX, hY] at h
  exact h

theorem dyadic_lower_sum (s : Finset ℕ) (D : ℝ)
    (hD : 0 ≤ D) (bounded : ∀ i ∈ s, (2 : ℝ) ^ i ≤ D) :
    (∑ i ∈ s, (2 : ℝ) ^ i) ≤ 2 * D := by
  by_cases hs : s.Nonempty
  · let k := s.max' hs
    have hk : k ∈ s := Finset.max'_mem s hs
    have hsub : s ⊆ range (k + 1) := by
      intro i hi
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (Finset.le_max' s i hi)
    have hle := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity : ∀ i ∈ range (k + 1), i ∉ s → (0 : ℝ) ≤ 2 ^ i)
    have hsum : (∑ i ∈ range (k + 1), (2 : ℝ) ^ i) = 2 ^ (k + 1) - 1 := by
      have hg := geom_sum_mul (2 : ℝ) (k + 1)
      norm_num at hg
      exact hg
    rw [hsum, pow_succ] at hle
    have hb := bounded k hk
    linarith
  · have hz : s = ∅ := not_nonempty_iff_eq_empty.mp hs
    simp [hz, hD]

theorem dyadic_upper_inverse_sum (s : Finset ℕ) (D : ℝ)
    (hD : 0 < D) (bounded : ∀ i ∈ s, D < (2 : ℝ) ^ i) :
    (∑ i ∈ s, ((2 : ℝ) ^ i)⁻¹) ≤ 2 / D := by
  by_cases hs : s.Nonempty
  · let k := s.min' hs
    have hk : k ∈ s := Finset.min'_mem s hs
    have hki : ∀ i ∈ s, k ≤ i := fun i hi => Finset.min'_le s i hi
    have hinj : ∀ i ∈ s, ∀ j ∈ s, i - k = j - k → i = j := by
      intro i hi j hj hij
      have h1 := hki i hi
      have h2 := hki j hj
      omega
    have hshift : (∑ i ∈ s, (1 / 2 : ℝ) ^ i) =
        (1 / 2 : ℝ) ^ k * ∑ j ∈ s.image (fun i => i - k), (1 / 2 : ℝ) ^ j := by
      rw [sum_image hinj, mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [← pow_add, Nat.add_sub_of_le (hki i hi)]
    have htail := summable_geometric_two.sum_le_tsum (s.image (fun i => i - k))
      (fun i _ => by positivity)
    rw [tsum_geometric_two] at htail
    have hsum : (∑ i ∈ s, (1 / 2 : ℝ) ^ i) ≤ (1 / 2 : ℝ) ^ k * 2 := by
      rw [hshift]
      exact mul_le_mul_of_nonneg_left htail (by positivity)
    have hinverse : ((2 : ℝ) ^ k)⁻¹ ≤ D⁻¹ := by
      exact (inv_le_inv₀ (by positivity) hD).mpr (bounded k hk).le
    simp only [one_div, inv_pow] at hsum
    calc
      (∑ i ∈ s, ((2 : ℝ) ^ i)⁻¹) ≤ ((2 : ℝ) ^ k)⁻¹ * 2 := hsum
      _ ≤ D⁻¹ * 2 := mul_le_mul_of_nonneg_right hinverse (by norm_num)
      _ = 2 / D := by ring
  · have hz : s = ∅ := not_nonempty_iff_eq_empty.mp hs
    rw [hz, sum_empty]
    positivity

theorem thirds_exchange (b x : ℝ) (hb : 0 < b) (hx : 0 ≤ x) :
    b ^ (1 / 3 : ℝ) * x ^ (2 / 3 : ℝ) =
      b⁻¹ ^ (1 / 3 : ℝ) * (b * x) ^ (2 / 3 : ℝ) := by
  rw [Real.mul_rpow hb.le hx, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le,
    ← mul_assoc, ← Real.rpow_add hb]
  norm_num

theorem le_two_cuberoot_of_cube_le (x y : ℝ) (hy : 0 ≤ y)
    (h : x ^ 3 ≤ 8 * y) : x ≤ 2 * y ^ (1 / 3 : ℝ) := by
  have hroot : (y ^ (1 / 3 : ℝ)) ^ 3 = y := by
    simpa using Real.rpow_inv_natCast_pow hy (by decide : (3 : ℕ) ≠ 0)
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, hroot]
  norm_num
  exact h

/-- The dyadic degree sum has no factor depending on the number of buckets. -/
theorem dyadic_degree_sum (s : Finset ℕ) (mass : ℕ → ℝ) (n m : ℝ)
    (hn : 0 < n) (hm : 0 < m)
    (hmass : ∀ i ∈ s, 0 ≤ mass i)
    (hcount : (∑ i ∈ s, mass i) ≤ n)
    (hdegree : (∑ i ∈ s, (2 : ℝ) ^ i * mass i) ≤ 4 * m) :
    (∑ i ∈ s, ((2 : ℝ) ^ i) ^ (1 / 3 : ℝ) * (mass i) ^ (2 / 3 : ℝ)) ≤
      4 * (n * m) ^ (1 / 3 : ℝ) := by
  let D := 4 * m / n
  let lo := s.filter (fun i => (2 : ℝ) ^ i ≤ D)
  let hi := s.filter (fun i => ¬ (2 : ℝ) ^ i ≤ D)
  let weight := fun i => ((2 : ℝ) ^ i) ^ (1 / 3 : ℝ) * (mass i) ^ (2 / 3 : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hlo_sub : lo ⊆ s := filter_subset _ _
  have hhi_sub : hi ⊆ s := filter_subset _ _
  have hlo_mass : ∀ i ∈ lo, 0 ≤ mass i := fun i hi => hmass i (hlo_sub hi)
  have hhi_mass : ∀ i ∈ hi, 0 ≤ mass i := fun i hi => hmass i (hhi_sub hi)
  have hlow : (∑ i ∈ lo, weight i) ≤ 2 * (n * m) ^ (1 / 3 : ℝ) := by
    have hB := dyadic_lower_sum lo D hD.le (fun i hi => (mem_filter.mp hi).2)
    have hN : (∑ i ∈ lo, mass i) ≤ n :=
      (sum_le_sum_of_subset_of_nonneg hlo_sub (fun i hi _ => hmass i hi)).trans hcount
    have hc := holder_one_third_cubed lo (fun i => (2 : ℝ) ^ i) mass
      (fun _ _ => by positivity) hlo_mass
    have hcube : (∑ i ∈ lo, weight i) ^ 3 ≤ 2 * D * n ^ 2 :=
      hc.trans (mul_le_mul hB (pow_le_pow_left₀ (sum_nonneg hlo_mass) hN 2)
        (sq_nonneg _) (by positivity))
    have hid : 2 * D * n ^ 2 = 8 * (n * m) := by
      dsimp [D]
      field_simp
      ring
    rw [hid] at hcube
    exact le_two_cuberoot_of_cube_le _ _ (by positivity) hcube
  have hhigh : (∑ i ∈ hi, weight i) ≤ 2 * (n * m) ^ (1 / 3 : ℝ) := by
    have hB := dyadic_upper_inverse_sum hi D hD
      (fun i hi => lt_of_not_ge (mem_filter.mp hi).2)
    have hN : (∑ i ∈ hi, (2 : ℝ) ^ i * mass i) ≤ 4 * m :=
      (sum_le_sum_of_subset_of_nonneg hhi_sub
        (fun i hi _ => mul_nonneg (by positivity) (hmass i hi))).trans hdegree
    have hN0 : ∀ i ∈ hi, 0 ≤ (2 : ℝ) ^ i * mass i :=
      fun i hi => mul_nonneg (by positivity) (hhi_mass i hi)
    have hc := holder_one_third_cubed hi (fun i => ((2 : ℝ) ^ i)⁻¹)
      (fun i => (2 : ℝ) ^ i * mass i) (fun _ _ => by positivity) hN0
    have hexchange : (∑ i ∈ hi, weight i) =
        ∑ i ∈ hi, (((2 : ℝ) ^ i)⁻¹) ^ (1 / 3 : ℝ) *
          ((2 : ℝ) ^ i * mass i) ^ (2 / 3 : ℝ) := by
      apply sum_congr rfl
      intro i hi
      exact thirds_exchange _ _ (by positivity) (hhi_mass i hi)
    rw [← hexchange] at hc
    have hcube : (∑ i ∈ hi, weight i) ^ 3 ≤ (2 / D) * (4 * m) ^ 2 :=
      hc.trans (mul_le_mul hB (pow_le_pow_left₀ (sum_nonneg hN0) hN 2)
        (sq_nonneg _) (by positivity))
    have hid : (2 / D) * (4 * m) ^ 2 = 8 * (n * m) := by
      dsimp [D]
      field_simp
      ring
    rw [hid] at hcube
    exact le_two_cuberoot_of_cube_le _ _ (by positivity) hcube
  have hsplit : (∑ i ∈ lo, weight i) + (∑ i ∈ hi, weight i) = ∑ i ∈ s, weight i :=
    sum_filter_add_sum_filter_not s (fun i => (2 : ℝ) ^ i ≤ D) weight
  change (∑ i ∈ s, weight i) ≤ _
  linarith

end GeneralizedSorting
