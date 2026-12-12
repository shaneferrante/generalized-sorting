import GeneralizedSorting.ConcretePrediction

namespace GeneralizedSorting

theorem clog_le_natural_log {N : ℕ} (hn : 2 ≤ N) :
    (Nat.clog 2 (N + 1) : ℝ) ≤ (2 / Real.log 2) * Real.log N := by
  have hL := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < N + 1)
  have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < N + 1)
  simp only [Nat.pred_eq_sub_one] at hp
  have hp' : (2 : ℝ) ^ (Nat.clog 2 (N + 1) - 1) ≤ (N : ℝ) := by
    exact_mod_cast (show 2 ^ (Nat.clog 2 (N + 1) - 1) ≤ N by omega)
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ (Nat.clog 2 (N + 1) - 1)) hp'
  rw [Real.log_pow] at hl
  have hcast : ((Nat.clog 2 (N + 1) - 1 : ℕ) : ℝ) = (Nat.clog 2 (N + 1) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [hcast] at hl
  have htwo : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  have he : ((2 / Real.log 2) * Real.log N) * Real.log 2 = 2 * Real.log N := by
    field_simp
  rw [he]
  nlinarith

theorem fourThirds_natural_log {N : ℕ} (hn : 2 ≤ N) :
    fourThirdsScale N ≤ (2 / Real.log 2) ^ (4 / 3 : ℝ) *
      ((N : ℝ) ^ (4 / 3 : ℝ) * (Real.log N) ^ (4 / 3 : ℝ)) := by
  rw [fourThirds_separate]
  have hl := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ Nat.clog 2 (N + 1))
    (clog_le_natural_log hn) (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have hn0 : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 / Real.log 2) hn0] at hl
  have hm := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (4 / 3 : ℝ))
  nlinarith

theorem publicGraphPrediction_queries_log {N : ℕ} (G : Input N) [DecidableRel G.Adj]
    (C : ℕ) (hn : 2 ≤ N) :
    ((publicGraphPrediction G C).queryCount : ℝ) ≤
      ((predictionQueryConstant C : ℝ) * (2 / Real.log 2) ^ (4 / 3 : ℝ)) *
        ((N : ℝ) ^ (4 / 3 : ℝ) * (Real.log N) ^ (4 / 3 : ℝ)) := by
  apply (publicGraphPrediction_queries G C (by omega)).trans
  have hm := mul_le_mul_of_nonneg_left (fourThirds_natural_log hn)
    (show (0 : ℝ) ≤ predictionQueryConstant C by positivity)
  simpa only [mul_assoc] using hm

end GeneralizedSorting
