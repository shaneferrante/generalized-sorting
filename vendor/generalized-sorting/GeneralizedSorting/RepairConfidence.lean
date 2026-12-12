import GeneralizedSorting.RepairTermination
import GeneralizedSorting.RepairBudget

namespace GeneralizedSorting

def repairTrials (N C : ℕ) : ℕ := (C + 3) * Nat.clog 2 (N + 1)

theorem repair_sampling_scale (N C : ℕ) :
    ((N + 1 : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ repairTrials N C ≤
      (((N + 1 : ℕ) : ℝ) ^ C)⁻¹ := by
  have hp := half_pow_clog_le (N + 1) (by omega)
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Nat.clog 2 (N + 1)) hp (C + 3)
  have hm := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 3 by positivity)
  have he : ((N + 1 : ℕ) : ℝ) ^ 3 * (((N + 1 : ℕ) : ℝ)⁻¹) ^ (C + 3) =
      (((N + 1 : ℕ) : ℝ) ^ C)⁻¹ := by
    rw [inv_pow, pow_add]
    field_simp
  rw [he] at hm
  simpa [repairTrials, pow_mul, Nat.mul_comm] using hm

theorem repair_uncapped_failure {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (C : ℕ)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) :
    (((repairLoop P (repairTrials N C) (repairFuel N) (repairInitial P)).law
      (fun q => q.answer h)) none).toReal ≤ (((N + 1 : ℕ) : ℝ) ^ C)⁻¹ :=
  (repairLoop_public_fuel_failure P h (repairTrials N C) hcover).trans (repair_sampling_scale N C)

end GeneralizedSorting
