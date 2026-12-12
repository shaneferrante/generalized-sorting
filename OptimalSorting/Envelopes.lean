import OptimalSorting.Phases
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

/-! Error envelopes for the three ordinary pairs and the finishing-call budget. -/
namespace OptimalSorting
open Real Finset SampleCount

theorem log_two_add_le {x s : ℝ} (hx : 1 ≤ x) (hs : 0 < s) (hs' : s ≤ 1) :
    log (2+x) ≤ (3/s)*x^s := by
  have hx' : 0 ≤ x := by linarith
  have h3 : (3:ℝ)^s ≤ 3 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs').trans_eq (Real.rpow_one _)
  calc
    _ ≤ log (3*x) := Real.log_le_log (by positivity) (by linarith)
    _ ≤ (3*x)^s / s := Real.log_le_rpow_div (by positivity) hs
    _ = (3:ℝ)^s * x^s / s := by rw [Real.mul_rpow (by norm_num) hx']
    _ ≤ 3*x^s/s := by gcongr
    _ = _ := by ring

/-- Each logarithm from a pair takes 1/98 of a power of d. After three square
roots its exponents total (1 + 1/2 + 1/4)/98 = 1/56. -/
theorem ordinary_step {d w z c A e : ℝ} (hd : 1 ≤ d) (hw : 0 ≤ w) (hwd : w ≤ d)
    (hc : 0 ≤ c) (hA : 1 ≤ A) (hC : 294*c ≤ A) (hwe : w ≤ A^2*d^e)
    (hz : z ≤ c*sqrt w*log (2+w)) : z ≤ A^2*d^(e/2+1/98 : ℝ) := by
  have hd' : 0 ≤ d := by linarith
  have hA' : 0 ≤ A := by linarith
  have hroot : sqrt w ≤ A*d^(e/2) := calc
    _ ≤ sqrt (A^2*d^e) := Real.sqrt_le_sqrt hwe
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg A),Real.sqrt_sq hA',Real.sqrt_eq_rpow,← Real.rpow_mul hd']; ring_nf
  have hlog : log (2+w) ≤ 294*d^(1/98:ℝ) := calc
    _ ≤ log (2+d) := Real.log_le_log (by positivity) (by linarith)
    _ ≤ _ := by convert log_two_add_le hd (by norm_num : 0 < (1/98:ℝ)) (by norm_num) using 1; norm_num
  calc
    z ≤ c*sqrt w*log (2+w) := hz
    _ ≤ c*(A*d^(e/2))*(294*d^(1/98:ℝ)) := by
      gcongr; exact Real.log_nonneg (by linarith)
    _ = (294*c)*A * (d^(e/2)*d^(1/98:ℝ)) := by ring
    _ ≤ A*A * (d^(e/2)*d^(1/98:ℝ)) := by gcongr
    _ = _ := by rw [Real.rpow_add (by linarith : 0 < d),sq]

theorem three_ordinary_pairs {d c : ℝ} (hd : 1 ≤ d) (hc : 0 ≤ c) (w : ℕ → ℝ)
    (hw : ∀ j ≤ 3, 0 ≤ w j ∧ w j ≤ d)
    (hs : ∀ j < 3, w (j+1) ≤ c*sqrt (w j)*log (2+w j)) :
    w 3 ≤ (max 1 (294*c))^2*d^(1/7:ℝ) := by
  let A := max 1 (294*c)
  have hA : 1 ≤ A := le_max_left ..
  have hC : 294*c ≤ A := le_max_right ..
  have h₀ : w 0 ≤ A^2*d^(1:ℝ) := by
    rw [Real.rpow_one]; exact (hw 0 (by decide)).2.trans
      (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hA))
  have step (j : ℕ) (hj : j < 3) (e : ℝ) (he : w j ≤ A^2*d^e) :=
    ordinary_step hd (hw j hj.le).1 (hw j hj.le).2 hc hA hC he (hs j hj)
  have h₁ := step 0 (by decide) 1 h₀
  have h₂ := step 1 (by decide) _ h₁
  have h₃ := step 2 (by decide) _ h₂
  change w 3 ≤ A^2*d^(1/7:ℝ)
  norm_num at h₃ ⊢
  exact h₃

/-- Finite-uniform Jensen at a random local density, including zero. -/
theorem average_rpow {Ω : Type*} [Fintype Ω] [Nonempty Ω] (d : Ω → ℝ) (hd : ∀ w, 0 ≤ d w)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    average (fun w => (d w)^s) ≤ (average d)^s := by
  let a : ℝ := (Fintype.card Ω : ℝ)⁻¹
  have hpos : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ _ : Ω, a = 1 := by simp [a,hpos.ne']
  have h := (Real.concaveOn_rpow hs hs').le_map_sum (t := (univ : Finset Ω))
    (w := fun _ => a) (p := d) (fun _ _ => by dsimp [a]; positivity) hsum (fun w _ => hd w)
  simpa only [smul_eq_mul,← Finset.mul_sum,a,average,div_eq_inv_mul] using h

namespace Phases

theorem finish_count_bound {l : ℕ} (hl : 1 ≤ l) :
    (finishCount l : ℝ) ≤ (1+63/log 2)*(l:ℝ)^(1/7:ℝ) := by
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hclog : 0 ≤ logb (2:ℝ) (((2+l)^3:ℕ):ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ (2+l)^3 from one_le_pow₀ (by omega)))
  have hceil := (Nat.ceil_lt_add_one hclog).le
  have hid : ⌈logb (2:ℝ) (((2+l)^3:ℕ):ℝ)⌉₊ = finishCount l := Real.natCeil_logb_natCast 2 _
  rw [hid] at hceil
  have hlog : log (2+(l:ℝ)) ≤ 21*(l:ℝ)^(1/7:ℝ) := by
    convert log_two_add_le hl' (by norm_num : 0 < (1/7:ℝ)) (by norm_num) using 1; norm_num
  have hr : 1 ≤ (l:ℝ)^(1/7:ℝ) := Real.one_le_rpow hl' (by norm_num)
  change ((Nat.clog 2 ((2+l)^3)):ℝ) ≤ _
  apply hceil.trans
  rw [Real.logb, Nat.cast_pow, Real.log_pow, Nat.cast_add]; norm_num
  have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 3)) hlog2.le
  linarith only [hdiv,hr,show (1+63/log 2)*(l:ℝ)^(1/7:ℝ) =
    (l:ℝ)^(1/7:ℝ) + 3*(21*(l:ℝ)^(1/7:ℝ))/log 2 by ring]

theorem finish_total_factor {l : ℕ} (hl : 1 ≤ l) {s : ℝ} (hs : s ≤ 6/7) :
    (finishCount l:ℝ)*(l:ℝ)^s ≤ (1+63/log 2)*l := by
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hpos : 0 ≤ 1+63/log 2 := by have := Real.log_pos (by norm_num : (1:ℝ)<2); positivity
  calc
    _ ≤ ((1+63/log 2)*(l:ℝ)^(1/7:ℝ))*(l:ℝ)^(6/7:ℝ) :=
      mul_le_mul (finish_count_bound hl) (Real.rpow_le_rpow_of_exponent_le hl' hs) (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc,← Real.rpow_add (by positivity)]; norm_num

end Phases
end OptimalSorting
