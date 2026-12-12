import GeneralizedSorting.ReductionCost
import Mathlib.Data.Nat.Sqrt

/-! Terminal accuracy is balanced against repair cost: r is approximately
sqrt(m/N)/log(N), rather than sqrt(m/N). This is required for the target
four-thirds logarithmic exponent. All runtime parameters are natural numbers.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

theorem rowAccurate_total_errors {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (h : HiddenOrder G) (r : ℕ) (ha : RowAccurate h entry.arcs r) :
    r * (arcErrors h entry.arcs).card ≤ entry.arcs.card := by
  have hd (v : Fin N) : arcDegree (arcErrors h entry.arcs) v =
      (badIn h entry.arcs v).card + (badOut h entry.arcs v).card := by
    rw [← incidentArcs_card (arcErrors h entry.arcs) v (fun _ he => (entry.legal (mem_filter.mp he).1).ne)]
    exact incident_errors_card entry h v
  have hs := sum_le_sum (fun v (_ : v ∈ (univ : Finset (Fin N))) => ha v)
  simp_rw [← hd, ← mul_sum, sum_arcDegree] at hs
  nlinarith

def terminalScale (N : ℕ) : ℕ := N * (Nat.clog 2 (N + 1)) ^ 2

def terminalParameter (N m : ℕ) : ℕ := Nat.sqrt (m / terminalScale N) + 1

theorem terminalScale_pos {N : ℕ} (hn : 0 < N) : 0 < terminalScale N := by
  have hL := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < N + 1)
  unfold terminalScale
  positivity

theorem terminalParameter_pos (N m : ℕ) : 0 < terminalParameter N m := by
  unfold terminalParameter; omega

theorem sqrtFloor_parameter_lower (m t : ℕ) (ht : 0 < t) :
    m ≤ t * (Nat.sqrt (m / t) + 1) ^ 2 := by
  have hs := Nat.lt_succ_sqrt' (m / t)
  have hd := Nat.mod_add_div m t
  have hr := Nat.mod_lt m ht
  have hm := Nat.mul_le_mul_left t (Nat.succ_le_of_lt hs)
  nlinarith

theorem sqrtFloor_parameter_cost (m t : ℕ) :
    (t : ℝ) * (Nat.sqrt (m / t) + 1 : ℕ) ≤ Real.sqrt ((t : ℝ) * m) + t := by
  have hs := Nat.sqrt_le' (m / t)
  have hd := Nat.div_mul_le_self m t
  have hprod := Nat.mul_le_mul_right t hs
  have hsq : (Nat.sqrt (m / t) : ℝ) ^ 2 * t ≤ m := by exact_mod_cast hprod.trans hd
  have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ (t : ℝ) * m by positivity)
  have hnonneg := Real.sqrt_nonneg ((t : ℝ) * m)
  have hmul := mul_le_mul_of_nonneg_right hsq (show (0 : ℝ) ≤ t by positivity)
  have hq : (t : ℝ) * Nat.sqrt (m / t) ≤ Real.sqrt ((t : ℝ) * m) := by nlinarith
  push_cast
  nlinarith

theorem sqrtFloor_parameter_error (m t : ℕ) (ht : 0 < t) :
    (m : ℝ) / (Nat.sqrt (m / t) + 1 : ℕ) ≤ Real.sqrt ((t : ℝ) * m) := by
  have hr : (0 : ℝ) < (Nat.sqrt (m / t) + 1 : ℕ) := by positivity
  apply (div_le_iff₀ hr).mpr
  have hl : (m : ℝ) ≤ t * ((Nat.sqrt (m / t) + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast sqrtFloor_parameter_lower m t ht
  have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ (t : ℝ) * m by positivity)
  have hnonneg := Real.sqrt_nonneg ((t : ℝ) * m)
  have hmul := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ m by positivity)
  have heq : (Real.sqrt ((t : ℝ) * m) * (Nat.sqrt (m / t) + 1 : ℕ)) ^ 2 =
      (t : ℝ) * m * ((Nat.sqrt (m / t) + 1 : ℕ) : ℝ) ^ 2 := by rw [mul_pow, hsqrt]
  have hsq : (m : ℝ) ^ 2 ≤ (Real.sqrt ((t : ℝ) * m) * (Nat.sqrt (m / t) + 1 : ℕ)) ^ 2 := by
    rw [heq]; nlinarith [hmul]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

theorem terminalParameter_cost (N m : ℕ) :
    (terminalScale N : ℝ) * terminalParameter N m ≤
      Real.sqrt ((terminalScale N : ℝ) * m) + terminalScale N :=
  sqrtFloor_parameter_cost m (terminalScale N)

theorem terminalParameter_error {N : ℕ} (m : ℕ) (hn : 0 < N) :
    (m : ℝ) / terminalParameter N m ≤ Real.sqrt ((terminalScale N : ℝ) * m) :=
  sqrtFloor_parameter_error m (terminalScale N) (terminalScale_pos hn)

end GeneralizedSorting
