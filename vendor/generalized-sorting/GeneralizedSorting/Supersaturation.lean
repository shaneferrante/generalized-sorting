import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Arithmetic core of rectangular four-cycle supersaturation

S denotes the number of unordered pairs of left endpoints with a chosen common
right neighbor; C denotes the four-cycle count. The moment hypotheses below
must be established by double counting for the graph representation. This is
an intermediate numerical lemma, not yet the complete graph theorem.
-/

namespace GeneralizedSorting

theorem rectangular_moment_bound (a b p S C : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p)
    (denseRight : 2 * b ≤ p) (denseLeft : 4 * a ^ 2 * b ≤ p ^ 2)
    (momentOne : p ^ 2 ≤ b * (2 * S + p))
    (momentTwo : 2 * S ^ 2 ≤ a ^ 2 * (2 * C + S)) :
    p ^ 4 / (32 * a ^ 2 * b ^ 2) ≤ C := by
  have hp2 : 2 * b * p ≤ p ^ 2 := by nlinarith
  have hpS : p ^ 2 ≤ 4 * b * S := by nlinarith
  have hSa : a ^ 2 ≤ S := by nlinarith
  have hS : 0 ≤ S := le_trans (sq_nonneg a) hSa
  have hSC : S ^ 2 ≤ 2 * a ^ 2 * C := by
    have hx : 0 ≤ S * (S - a ^ 2) := mul_nonneg hS (sub_nonneg.mpr hSa)
    nlinarith
  have hsq : (p ^ 2) ^ 2 ≤ (4 * b * S) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg p) hpS 2
  have hmain : p ^ 4 ≤ 32 * a ^ 2 * b ^ 2 * C := calc
    p ^ 4 = (p ^ 2) ^ 2 := by ring
    _ ≤ (4 * b * S) ^ 2 := hsq
    _ = (16 * b ^ 2) * S ^ 2 := by ring
    _ ≤ (16 * b ^ 2) * (2 * a ^ 2 * C) :=
      mul_le_mul_of_nonneg_left hSC (by positivity)
    _ = 32 * a ^ 2 * b ^ 2 * C := by ring
  apply (div_le_iff₀ (by positivity : 0 < 32 * a ^ 2 * b ^ 2)).mpr
  nlinarith [hmain]

/-- The paper's density condition implies both inequalities used above. -/
theorem rectangular_density_conditions (a b p : ℝ)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (dense : 2 * (a * Real.sqrt b + b * Real.sqrt a) ≤ p) :
    0 ≤ p ∧ 2 * b ≤ p ∧ 4 * a ^ 2 * b ≤ p ^ 2 := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hsa := Real.sq_sqrt ha0
  have hsb := Real.sq_sqrt hb0
  have hsa0 := Real.sqrt_nonneg a
  have hsb0 := Real.sqrt_nonneg b
  have hsa1 : 1 ≤ Real.sqrt a := by nlinarith
  have hab : 0 ≤ a * Real.sqrt b := mul_nonneg ha0 hsb0
  have hba : 0 ≤ b * Real.sqrt a := mul_nonneg hb0 hsa0
  have hp : 0 ≤ p := by linarith
  have hpb : 2 * b ≤ p := by
    have hxb := mul_le_mul_of_nonneg_left hsa1 hb0
    nlinarith
  have hpa : 2 * a * Real.sqrt b ≤ p := by nlinarith
  have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * a * Real.sqrt b) hpa 2
  refine ⟨hp, hpb, ?_⟩
  nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hsb.le)]

end GeneralizedSorting
