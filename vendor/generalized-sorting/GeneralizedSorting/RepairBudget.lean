import GeneralizedSorting.NaturalLogBalance

namespace GeneralizedSorting

def repairErrorBudget (N : ℕ) : ℕ := 10 * balancedBase N * (cubeFloor (balancedBase N) + 1)

def repairQueryBudget (N C : ℕ) : ℕ :=
  2 * (repairErrorBudget N + N) + 4 * N * ((C + 6) * Nat.clog 2 (N + 1))

theorem fourThirds_root_factor {N : ℕ} (hn : 0 < N) :
    (balancedBase N : ℝ) * (balancedBase N : ℝ) ^ (1 / 3 : ℝ) = fourThirdsScale N := by
  have hx : (0 : ℝ) < balancedBase N := by exact_mod_cast balancedBase_pos hn
  conv_lhs => lhs; rw [← Real.rpow_one (balancedBase N : ℝ)]
  rw [← Real.rpow_add hx]
  norm_num [fourThirdsScale]

theorem repairErrorBudget_lower {N : ℕ} (hn : 0 < N) :
    10 * fourThirdsScale N ≤ (repairErrorBudget N : ℝ) := by
  have hh := mul_le_mul_of_nonneg_left (cubeFloor_real_lower (balancedBase N))
    (show (0 : ℝ) ≤ 10 * balancedBase N by positivity)
  rw [mul_assoc, fourThirds_root_factor hn] at hh
  simpa [repairErrorBudget] using hh

theorem repairErrorBudget_upper {N : ℕ} (hn : 0 < N) :
    (repairErrorBudget N : ℝ) ≤ 20 * fourThirdsScale N := by
  have hx : (1 : ℝ) ≤ balancedBase N := by exact_mod_cast balancedBase_pos hn
  have hroot := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hh := cubeFloor_real_upper (balancedBase N)
  have hc : (cubeFloor (balancedBase N) : ℝ) + 1 ≤ 2 * (balancedBase N : ℝ) ^ (1 / 3 : ℝ) := by linarith
  have hm := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 10 * balancedBase N by positivity)
  have he : 10 * (balancedBase N : ℝ) * (2 * (balancedBase N : ℝ) ^ (1 / 3 : ℝ)) =
      20 * fourThirdsScale N := by rw [← fourThirds_root_factor hn]; ring
  rw [he] at hm
  simpa [repairErrorBudget] using hm

theorem balancedBase_le_fourThirds {N : ℕ} (hn : 0 < N) :
    (balancedBase N : ℝ) ≤ fourThirdsScale N :=
  Real.self_le_rpow_of_one_le (by exact_mod_cast balancedBase_pos hn) (by norm_num)

theorem vertices_le_fourThirds {N : ℕ} (hn : 0 < N) : (N : ℝ) ≤ fourThirdsScale N := by
  have hL := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < N + 1)
  have hnL : N ≤ balancedBase N := by dsimp [balancedBase]; nlinarith
  exact (show (N : ℝ) ≤ balancedBase N by exact_mod_cast hnL).trans (balancedBase_le_fourThirds hn)

theorem repairQueryBudget_bound {N : ℕ} (C : ℕ) (hn : 0 < N) :
    (repairQueryBudget N C : ℝ) ≤ (4 * C + 66 : ℝ) * fourThirdsScale N := by
  have he := repairErrorBudget_upper hn
  have hn' := vertices_le_fourThirds hn
  have hl := mul_le_mul_of_nonneg_left (balancedBase_le_fourThirds hn)
    (show (0 : ℝ) ≤ 4 * ((C : ℝ) + 6) by positivity)
  dsimp [repairQueryBudget]
  push_cast
  simp only [balancedBase, Nat.cast_mul] at hl
  nlinarith

end GeneralizedSorting
