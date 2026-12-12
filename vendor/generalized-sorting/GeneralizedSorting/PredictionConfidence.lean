import GeneralizedSorting.StoppingThreshold
import GeneralizedSorting.LogBounds

namespace GeneralizedSorting

def predictionConfidence (N C : ℕ) : ℕ := (N + 1) ^ (C + 6)

theorem prediction_union_factor {N : ℕ} (hn : 0 < N) :
    reductionFuel N * (1 + (degreeIndices N).card ^ 2) + 1 ≤ (N + 1) ^ 6 := by
  have hL := clog_le_vertices N
  have hK : (degreeIndices N).card ≤ 3 * N := (degreeIndices_card_le hn).trans (Nat.mul_le_mul_left 3 hL)
  have hR : reductionFuel N ≤ 2 * N := Nat.mul_le_mul_left 2 hL
  have hsq := Nat.pow_le_pow_left hK 2
  have hprod := Nat.mul_le_mul hR (Nat.add_le_add_left hsq 1)
  nlinarith [Nat.zero_le (N ^ 6), Nat.zero_le (N ^ 5), Nat.zero_le (N ^ 4), Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]

theorem predictionConfidence_pos (N C : ℕ) : 0 < predictionConfidence N C := by
  unfold predictionConfidence; positivity

theorem prediction_failure_scale {N : ℕ} (C : ℕ) (hn : 0 < N) :
    ((reductionFuel N : ℝ) * (1 + ((degreeIndices N).card : ℝ) ^ 2) + 1) /
      predictionConfidence N C ≤ (((N + 1 : ℕ) : ℝ) ^ C)⁻¹ := by
  have hnum : ((reductionFuel N : ℝ) * (1 + ((degreeIndices N).card : ℝ) ^ 2) + 1) ≤
      ((N + 1 : ℕ) : ℝ) ^ 6 := by exact_mod_cast prediction_union_factor hn
  have hdiv := div_le_div_of_nonneg_right hnum
    (show (0 : ℝ) ≤ predictionConfidence N C by positivity)
  apply hdiv.trans_eq
  dsimp [predictionConfidence]
  push_cast
  rw [pow_add]
  field_simp

end GeneralizedSorting
