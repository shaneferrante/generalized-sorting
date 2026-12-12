import GeneralizedSorting.StoppingThreshold
import GeneralizedSorting.LogBounds

namespace GeneralizedSorting

theorem fourThirds_nonneg (N : ℕ) : 0 ≤ fourThirdsScale N := Real.rpow_nonneg (by positivity) _

theorem fourThirds_cube (N : ℕ) : fourThirdsScale N ^ 3 = (balancedBase N : ℝ) ^ 4 := by
  rw [fourThirdsScale, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem fourThirds_factor {N : ℕ} (hn : 0 < N) :
    (balancedBase N : ℝ) ^ (2 / 3 : ℝ) * fourThirdsScale N = (balancedBase N : ℝ) ^ 2 := by
  have hx : (0 : ℝ) < balancedBase N := by exact_mod_cast balancedBase_pos hn
  rw [fourThirdsScale, ← Real.rpow_add hx]
  norm_num

theorem fourThirds_square {N : ℕ} (hn : 0 < N) :
    fourThirdsScale N ^ 2 = (balancedBase N : ℝ) ^ 2 * (balancedBase N : ℝ) ^ (2 / 3 : ℝ) := by
  have hx : (0 : ℝ) < balancedBase N := by exact_mod_cast balancedBase_pos hn
  rw [fourThirdsScale, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  rw [← Real.rpow_natCast (balancedBase N : ℝ) 2, ← Real.rpow_add hx]
  norm_num

theorem reduction_balance {N : ℕ} (hn : 0 < N) :
    (N : ℝ) ^ 3 * (Nat.clog 2 (N + 1) : ℝ) ^ 2 / stoppingThreshold N ≤ fourThirdsScale N := by
  have hM : (0 : ℝ) < stoppingThreshold N := by exact_mod_cast stoppingThreshold_pos hn
  apply (div_le_iff₀ hM).mpr
  have hm := mul_le_mul_of_nonneg_right (stoppingThreshold_lower N) (fourThirds_nonneg N)
  have he : 32 * (N : ℝ) * (balancedBase N : ℝ) ^ (2 / 3 : ℝ) * fourThirdsScale N =
      32 * N * (balancedBase N : ℝ) ^ 2 := by rw [mul_assoc, fourThirds_factor hn]
  rw [he] at hm
  have hx : (balancedBase N : ℝ) = N * (Nat.clog 2 (N + 1) : ℝ) := by simp [balancedBase]
  rw [hx] at hm
  nlinarith [show (0 : ℝ) ≤ (N : ℝ) ^ 3 * (Nat.clog 2 (N + 1) : ℝ) ^ 2 by positivity]

theorem terminal_sqrt_balance {N : ℕ} (hn : 0 < N) :
    Real.sqrt ((terminalScale N : ℝ) * stoppingThreshold N) ≤ 8 * fourThirdsScale N := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (by norm_num) (fourThirds_nonneg N), ?_⟩
  have hm := mul_le_mul_of_nonneg_left (stoppingThreshold_upper hn)
    (show (0 : ℝ) ≤ terminalScale N by positivity)
  apply hm.trans_eq
  rw [mul_pow, fourThirds_square hn]
  simp only [terminalScale, balancedBase, Nat.cast_mul, Nat.cast_pow]
  ring

theorem terminal_scale_balance {N : ℕ} (hn : 0 < N) :
    (terminalScale N : ℝ) ≤ 2 * fourThirdsScale N := by
  have hL : (Nat.clog 2 (N + 1) : ℝ) ^ 2 ≤ 4 * N := by exact_mod_cast clog_square_le_four_vertices hn
  have hm := mul_le_mul_of_nonneg_left hL
    (show (0 : ℝ) ≤ (N : ℝ) ^ 3 * (Nat.clog 2 (N + 1) : ℝ) ^ 4 by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (by norm_num) (fourThirds_nonneg N))
    (by decide : 3 ≠ 0)).mp
  rw [mul_pow, fourThirds_cube]
  simp only [terminalScale, balancedBase, Nat.cast_mul, Nat.cast_pow]
  nlinarith [show (0 : ℝ) ≤ (N : ℝ) ^ 4 * (Nat.clog 2 (N + 1) : ℝ) ^ 4 by positivity]

theorem retained_errors_balance {N : ℕ} (hn : 0 < N) :
    (N : ℝ) * reductionFuel N + Real.sqrt ((terminalScale N : ℝ) * stoppingThreshold N) ≤
      10 * fourThirdsScale N := by
  have hx : (1 : ℝ) ≤ balancedBase N := by exact_mod_cast balancedBase_pos hn
  have hp := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1 : ℝ) ≤ 4 / 3)
  simp only [Real.rpow_one] at hp
  change (balancedBase N : ℝ) ≤ fourThirdsScale N at hp
  have hR : (N : ℝ) * reductionFuel N = 2 * (balancedBase N : ℝ) := by
    simp [reductionFuel, balancedBase]; ring
  rw [hR]
  linarith [terminal_sqrt_balance hn]

theorem fourThirds_separate (N : ℕ) :
    fourThirdsScale N = (N : ℝ) ^ (4 / 3 : ℝ) * (Nat.clog 2 (N + 1) : ℝ) ^ (4 / 3 : ℝ) := by
  simp only [fourThirdsScale, balancedBase, Nat.cast_mul]
  exact Real.mul_rpow (by positivity) (by positivity)

end GeneralizedSorting
