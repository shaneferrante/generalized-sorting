import GeneralizedSorting.AssemblePrediction
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A public bounded scan for an integer cube root. Its bound is the input
integer, which is polynomial in N for the stopping-parameter application.
The machine cost of the scan is still a separate obligation.
-/

namespace GeneralizedSorting

def cubeFloor (x : ℕ) : ℕ := Nat.findGreatest (fun q => q ^ 3 ≤ x) x

theorem cubeFloor_cube_le (x : ℕ) : cubeFloor x ^ 3 ≤ x :=
  Nat.findGreatest_spec (P := fun q => q ^ 3 ≤ x) (Nat.zero_le x) (by simp)

theorem cubeFloor_succ_cube (x : ℕ) : x < (cubeFloor x + 1) ^ 3 := by
  by_cases hb : cubeFloor x + 1 ≤ x
  · exact Nat.lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun q => q ^ 3 ≤ x) (by omega : cubeFloor x < cubeFloor x + 1) hb)
  · have hpos : 1 ≤ cubeFloor x + 1 := by omega
    have hp : cubeFloor x + 1 ≤ (cubeFloor x + 1) ^ 3 := by
      simpa using Nat.pow_le_pow_right hpos (by decide : 1 ≤ 3)
    omega

theorem cubeFloor_real_lower (x : ℕ) : (x : ℝ) ^ (1 / 3 : ℝ) ≤ cubeFloor x + 1 := by
  have hx : (0 : ℝ) ≤ x := by positivity
  have hb : (0 : ℝ) ≤ cubeFloor x + 1 := by positivity
  have hpow : (x : ℝ) ≤ (cubeFloor x + 1 : ℕ) ^ 3 := by exact_mod_cast (cubeFloor_succ_cube x).le
  have hroot := Real.rpow_le_rpow hx hpow (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have he : (((cubeFloor x + 1 : ℕ) : ℝ) ^ 3) ^ (1 / 3 : ℝ) = cubeFloor x + 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  simpa only [he] using hroot

theorem cubeFloor_real_upper (x : ℕ) : (cubeFloor x : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := by
  have hpow : (cubeFloor x : ℝ) ^ 3 ≤ x := by exact_mod_cast cubeFloor_cube_le x
  have hroot := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have he : ((cubeFloor x : ℝ) ^ 3) ^ (1 / 3 : ℝ) = cubeFloor x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rwa [he] at hroot

end GeneralizedSorting
