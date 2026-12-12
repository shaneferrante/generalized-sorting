import GeneralizedSorting.RepairKernelLaw
import GeneralizedSorting.RepairConfidence

namespace GeneralizedSorting
open Finset

def repairRecordThreshold (N C : ℕ) : ℕ := (C + 6) * Nat.clog 2 (N + 1)

theorem repair_record_scale (N C : ℕ) :
    ((N + 1 : ℕ) * (N ^ 2 + 1) : ℝ) / (2 : ℝ) ^ repairRecordThreshold N C ≤
      (((N + 1 : ℕ) : ℝ) ^ (C + 3))⁻¹ := by
  have hv : ((N + 1 : ℕ) * (N ^ 2 + 1) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 3 := by
    push_cast
    nlinarith [sq_nonneg (N : ℝ)]
  have hh := mul_le_mul_of_nonneg_right hv
    (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ repairRecordThreshold N C by positivity)
  have he : ((2 : ℝ) ^ repairRecordThreshold N C)⁻¹ = (1 / 2 : ℝ) ^ repairRecordThreshold N C := by
    simp [inv_pow, one_div]
  rw [div_eq_mul_inv, he]
  apply hh.trans
  simpa only [repairTrials, repairRecordThreshold, Nat.add_assoc] using repair_sampling_scale N (C + 3)

theorem repairMarkedWalk_confidence {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel C : ℕ) (u : Fin N)
    (hcover : ∀ v w, G.Adj v w → underlyingEdges P.arcs v w) :
    eventProbability (markedWalk (repairMarkedKernel P h trials u) fuel (some (repairInitial P)))
      (univ.filter (fun out => out.1.isSome ∧ repairRecordThreshold N C ≤ out.2.val)) ≤
      (((N + 1 : ℕ) : ℝ) ^ (C + 3))⁻¹ :=
  (repairMarkedWalk_tail P h trials fuel (repairRecordThreshold N C) u hcover).trans
    (repair_record_scale N C)

end GeneralizedSorting
