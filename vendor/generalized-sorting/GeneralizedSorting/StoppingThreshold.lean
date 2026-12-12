import GeneralizedSorting.IntegerCubeRoot

namespace GeneralizedSorting

def balancedBase (N : ℕ) : ℕ := N * Nat.clog 2 (N + 1)

def stoppingThreshold (N : ℕ) : ℕ := 32 * N * (cubeFloor (balancedBase N ^ 2) + 1)

noncomputable def fourThirdsScale (N : ℕ) : ℝ := (balancedBase N : ℝ) ^ (4 / 3 : ℝ)

theorem balancedBase_pos {N : ℕ} (hn : 0 < N) : 0 < balancedBase N := by
  have hL := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < N + 1)
  unfold balancedBase; positivity

theorem stoppingThreshold_pos {N : ℕ} (hn : 0 < N) : 0 < stoppingThreshold N := by
  unfold stoppingThreshold; positivity

theorem cubeFloor_square_dominates (x : ℕ) : x ≤ (cubeFloor (x ^ 2) + 1) ^ 2 := by
  have hb : 1 ≤ cubeFloor (x ^ 2) + 1 := by omega
  have hpow := Nat.pow_le_pow_right hb (by decide : 3 ≤ 4)
  have hs := (cubeFloor_succ_cube (x ^ 2)).le.trans hpow
  apply (pow_le_pow_iff_left₀ (Nat.zero_le x) (by positivity) (by decide : 2 ≠ 0)).mp
  simpa [← pow_mul] using hs

theorem stoppingThreshold_density {N : ℕ} (hn : 0 < N) :
    16 * (N : ℝ) * Real.sqrt (((degreeIndices N).card : ℝ) * N) ≤ stoppingThreshold N := by
  let B := cubeFloor (balancedBase N ^ 2) + 1
  have hK := degreeIndices_card_le hn
  have hB : balancedBase N ≤ B ^ 2 := cubeFloor_square_dominates (balancedBase N)
  have hKN : (degreeIndices N).card * N ≤ (2 * B) ^ 2 := by
    have hm := Nat.mul_le_mul_right N hK
    dsimp [balancedBase] at hB
    nlinarith
  have hsq : Real.sqrt (((degreeIndices N).card : ℝ) * N) ≤ 2 * B := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by exact_mod_cast hKN⟩
  have hmul := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 16 * N by positivity)
  convert hmul using 1
  simp only [stoppingThreshold, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  dsimp [B]
  push_cast
  ring

theorem cubeFloor_square_root (x : ℕ) : ((x ^ 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) = (x : ℝ) ^ (2 / 3 : ℝ) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem stoppingThreshold_lower (N : ℕ) :
    32 * (N : ℝ) * (balancedBase N : ℝ) ^ (2 / 3 : ℝ) ≤ stoppingThreshold N := by
  have hb := cubeFloor_real_lower (balancedBase N ^ 2)
  rw [cubeFloor_square_root] at hb
  have hm := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 32 * N by positivity)
  simpa only [stoppingThreshold, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using hm

theorem stoppingThreshold_upper {N : ℕ} (hn : 0 < N) :
    (stoppingThreshold N : ℝ) ≤ 64 * N * (balancedBase N : ℝ) ^ (2 / 3 : ℝ) := by
  have hb := cubeFloor_real_upper (balancedBase N ^ 2)
  rw [cubeFloor_square_root] at hb
  have hx : (1 : ℝ) ≤ balancedBase N := by exact_mod_cast balancedBase_pos hn
  have hroot := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hx (by norm_num : (0 : ℝ) ≤ 2 / 3)
  norm_num at hroot
  have hB : (cubeFloor (balancedBase N ^ 2) : ℝ) + 1 ≤ 2 * (balancedBase N : ℝ) ^ (2 / 3 : ℝ) := by linarith
  have hm := mul_le_mul_of_nonneg_left hB (show (0 : ℝ) ≤ 32 * N by positivity)
  simp only [stoppingThreshold, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  nlinarith

end GeneralizedSorting
