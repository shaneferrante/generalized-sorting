import OptimalSorting.Refinement
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OptimalSorting.Refinement
open Finset SampleCount Dense Real

/-- A tangent line bounds the average logarithm, including when all error counts vanish. -/
theorem average_log_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ)
    (hX : ∀ w, 0 < X w) (a : ℝ) (ha : 0 < a) (hm : average X ≤ a) :
    average (fun w => log (X w)) ≤ log a := by
  have h (w : Ω) : log (X w) ≤ (log a-1) + (1/a)*X w := by
    have ht := Real.log_le_sub_one_of_pos (div_pos (hX w) ha)
    rw [Real.log_div (hX w).ne' ha.ne'] at ht
    linarith [show (1/a)*X w = X w/a by ring]
  have ht := average_mono _ _ h
  rw [average_add, average_const, average_mul] at ht
  have hp := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1/a)
  rw [one_div_mul_cancel ha.ne'] at hp
  linarith

theorem log_step {c D q : ℝ} (hc : 0 ≤ c) (hD : 2 ≤ D) (hDc : 9*c ≤ D)
    (hq : 1 ≤ q) : c * log (2 + D^2*q^5) ≤ D^2*q^2 := by
  have hDpos : 0 < D := by linarith
  have hqpos : 0 < q := by linarith
  have hq5 : 1 ≤ q^5 := one_le_pow₀ hq
  have harg : 2+D^2*q^5 ≤ (2*D)^2*q^5 := by
    have hh : 2 + D^2 ≤ (2*D)^2 := by nlinarith [sq_nonneg (D-1)]
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ q^5 by positivity)]
  have hlog := Real.log_le_log (by positivity) harg
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  have hlog' : log (2+D^2*q^5) ≤ 4*D + 5*q := by
    linarith [Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ)<2) hDpos),
      Real.log_le_sub_one_of_pos hqpos]
  have hscale : q ≤ q^2 := by nlinarith [mul_le_mul_of_nonneg_right hq hqpos.le]
  have hh : 4*D+5*q ≤ 9*D*q^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (hq.trans hscale) hDpos.le,
      mul_le_mul_of_nonneg_right (show 1 ≤ D by linarith) hqpos.le,
      mul_le_mul_of_nonneg_left hscale hDpos.le]
  calc
    _ ≤ c*(9*D*q^2) := by gcongr; exact hlog'.trans hh
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDc hDpos.le) (sq_nonneg q)]

variable {E Ω : Type*} [DecidableEq E] [Fintype Ω]

noncomputable def errors (bad F : Ω → Finset E) := volume (fun w => F w ∩ bad w)

theorem errors_mono (bad : Ω → Finset E) {F H : Ω → Finset E} (h : ∀ w, F w ⊆ H w) :
    errors bad F ≤ errors bad H := volume_mono fun w => inter_subset_inter (h w) (Subset.refl _)

noncomputable def ErrorBound (step : Ω → Filter E) (bad : Ω → Finset E) (n c : ℝ)
    (r v : ℕ) (F : Ω → Finset E) : Prop :=
  let U := fun w => F w \ (F w ∩ (step w r v (F w)).held)
  errors bad U ≤ c*n*(Q r)*log (2+errors bad F/(n*Q r))

theorem committed_errors_add (step : Ω → Filter E) (bad : Ω → Finset E)
    (r v : ℕ) (F : Ω → Finset E) :
    let U := fun w => F w \ (F w ∩ (step w (r+1) v (F w)).held)
    let Y := fun w => (visit (step w) r (2*v) (U w)).held
    let Z := fun w => (visit (step w) r (2*v+1) (Y w)).held
    errors bad (fun w => F w \ (visit (step w) (r+1) v (F w)).held) =
      errors bad (fun w => U w \ Y w) + errors bad (fun w => Y w \ Z w) := by
  intro U Y Z
  simp only [errors,volume,← average_add]
  congr 1; funext w
  obtain ⟨he,hd⟩ := committed_split (step w) r v (F w)
  rw [he,union_inter_distrib_right, card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
  push_cast; rfl

theorem subtree_errors (step : Ω → Filter E) (bad : Ω → Finset E) (n c D : ℝ)
    (hn : 0 < n) (hc : 0 ≤ c) (hD : 2 ≤ D) (hDc : 9*c ≤ D)
    (r v : ℕ) (F : Ω → Finset E) (hh : OnNodes step (ErrorBound step bad n c) r v F)
    (hF : errors bad F ≤ D^2*n*(Q r:ℝ)^6) :
    errors bad (fun w => F w \ (visit (step w) r v (F w)).held) ≤ 64*D^2*n*(B r) := by
  induction r generalizing F v with
  | zero =>
    simp [visit,Q,B] at *; linarith
  | succ r ih =>
    let q : ℝ := Q (r+1)
    let U := fun w => F w \ (F w ∩ (step w (r+1) v (F w)).held)
    let Y := fun w => (visit (step w) r (2*v) (U w)).held
    have hq : 1 ≤ q := by dsimp only [q]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ Q (r+1))
    have hq' : 0 < q := by linarith
    have hlocal : errors bad U ≤ c*n*q*log (2+errors bad F/(n*q)) := hh.1
    have hfrac : errors bad F/(n*q) ≤ D^2*q^5 := (div_le_iff₀ (mul_pos hn hq')).mpr (by
      change errors bad F ≤ D^2*n*q^6 at hF; linarith only [hF,show D^2*n*q^6 = D^2*q^5*(n*q) by ring])
    have herr : 0 ≤ errors bad F := by dsimp [errors,volume,average]; positivity
    have hlog := Real.log_le_log (by positivity : 0 < 2+errors bad F/(n*q))
      (add_le_add_left hfrac 2)
    have hstep := log_step hc hD hDc hq
    have heq : q^3 = (Q r:ℝ)^6 := by simp [q,Q_succ]; ring
    have hU : errors bad U ≤ D^2*n*(Q r:ℝ)^6 := calc
      _ ≤ c*n*q*log (2+D^2*q^5) := hlocal.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
      _ = (n*q)*(c*log (2+D^2*q^5)) := by ring
      _ ≤ (n*q)*(D^2*q^2) := by gcongr
      _ = _ := by rw [← heq]; ring
    have hY : errors bad Y ≤ errors bad U := errors_mono _ fun w => visit_subset ..
    have ha := ih (2*v) U hh.2.1 hU
    have hb := ih (2*v+1) Y hh.2.2 (hY.trans hU)
    rw [committed_errors_add]
    exact (add_le_add ha hb).trans_eq (by simp [B,pow_succ]; ring)

/-- Initialize below the root using W ≤ n² and log(n+2) ≤ Q²; the prediction may itself
be random. There is no requirement on the root error of size n Q⁶. -/
theorem root_errors (step : Ω → Filter E) (bad : Ω → Finset E) (n c D : ℝ)
    (hn : 0 < n) (hc : 0 ≤ c) (hD : 2 ≤ D) (hDc : 9*c ≤ D)
    (r v : ℕ) (F : Ω → Finset E) (hh : OnNodes step (ErrorBound step bad n c) (r+1) v F)
    (hF : errors bad F ≤ n^2) (hL : log (2+n) ≤ (Q (r+1):ℝ)^2) :
    errors bad (fun w => F w \ (visit (step w) (r+1) v (F w)).held) ≤ 64*D^2*n*(B (r+1)) := by
  let q : ℝ := Q (r+1)
  let U := fun w => F w \ (F w ∩ (step w (r+1) v (F w)).held)
  let Y := fun w => (visit (step w) r (2*v) (U w)).held
  have hq : 1 ≤ q := by dsimp only [q]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ Q (r+1))
  have hqp : 0 < q := by linarith
  have hfrac : errors bad F/(n*q) ≤ n := (div_le_iff₀ (by positivity)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg n)])
  have hpos : 0 ≤ errors bad F := by dsimp [errors,volume,average]; positivity
  have hlog := (Real.log_le_log (by positivity : 0 < 2+errors bad F/(n*q))
    (add_le_add_left hfrac 2)).trans hL
  have hlocal : errors bad U ≤ c*n*q*log (2+errors bad F/(n*q)) := hh.1
  have hscale : q^3 = (Q r:ℝ)^6 := by simp [q,Q_succ]; ring
  have hU : errors bad U ≤ D^2*n*(Q r:ℝ)^6 := calc
    _ ≤ c*n*q*q^2 := hlocal.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ = c*(n*q^3) := by ring
    _ ≤ D^2*(n*q^3) := by gcongr; nlinarith [sq_nonneg (D-1)]
    _ = _ := by rw [← hscale]; ring
  have hY := (errors_mono bad (F := Y) (H := U) fun w => visit_subset ..).trans hU
  have ha := subtree_errors step bad n c D hn hc hD hDc r (2*v) U hh.2.1 hU
  have hb := subtree_errors step bad n c D hn hc hD hDc r (2*v+1) Y hh.2.2 hY
  rw [committed_errors_add]
  exact (add_le_add ha hb).trans_eq (by simp [B,pow_succ]; ring)

end OptimalSorting.Refinement
