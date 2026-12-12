import OptimalSorting.WitnessRisk

namespace OptimalSorting.Screening
open SampleCount Real

theorem bin_exp (p t : ℝ) (n : ℕ) :
    bin p n (fun j => exp (t*j)) = (1+p*(exp t - 1))^n := by
  induction n with
  | zero => simp [bin]
  | succ n ih =>
    simp only [bin, ih]
    have he : (fun j : ℕ => exp (t*(j+1 : ℕ))) = fun j : ℕ => exp t * exp (t*j) := by
      funext j; push_cast; rw [mul_add, mul_one, Real.exp_add, mul_comm]
    rw [he, bin_mul, ih, pow_succ]; ring

/-- The event is any threshold for which the exponential dominates its indicator. -/
theorem bin_exp_tail (p t a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ)
    (event : ℕ → Prop) [DecidablePred event] (h : ∀ j, event j → a ≤ t*j) :
    bin p n (fun j => if event j then 1 else 0) ≤ exp (n*p*(exp t-1)-a) := by
  have hb : 0 ≤ 1+p*(exp t-1) := by nlinarith [mul_nonneg hp (exp_nonneg t)]
  have he : (1+p*(exp t-1))^n ≤ exp (n*p*(exp t-1)) := by
    rw [mul_assoc, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hb (by linarith only [Real.add_one_le_exp (p*(exp t-1))]) n
  calc
    _ ≤ bin p n (fun j => exp (-a)*exp (t*j)) := by
      apply bin_mono p hp hp' n
      intro j; split
      next hj => rw [← exp_add, Real.one_le_exp_iff]; linarith [h j hj]
      next => positivity
    _ = exp (-a)*(1+p*(exp t-1))^n := by rw [bin_mul, bin_exp]
    _ ≤ exp (-a)*exp (n*p*(exp t-1)) := by gcongr
    _ = _ := by rw [← exp_add]; congr 1; ring

private theorem log_tilt : (1:ℝ)/5 ≤ log (5/4) ∧ log (5/4) ≤ 1/4 := by
  have h1 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (5/4)⁻¹)
  rw [Real.log_inv] at h1
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)
  constructor <;> linarith

/-- At a degree fraction p below half the threshold, the mask is very rarely positive. -/
theorem mask_false_positive {p s : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hps : p ≤ s/2)
    (n : ℕ) :
    bin p n (fun j => if (3/4:ℝ)*s*n ≤ j then 1 else 0) ≤ exp (-(n:ℝ)*s/80) := by
  let t := log (5/4)
  have ht : 0 ≤ t := by dsimp [t]; linarith [log_tilt.1]
  have h := bin_exp_tail p t (t*((3/4:ℝ)*s*n)) hp hp' n
    (fun j => (3/4:ℝ)*s*n ≤ j) (fun j hj => mul_le_mul_of_nonneg_left hj ht)
  refine h.trans (exp_le_exp.mpr ?_)
  have he : exp t = 5/4 := Real.exp_log (by norm_num)
  rw [he]
  have hs : 0 ≤ s := by linarith
  have hc : p*(5/4-1)-t*(3/4*s) ≤ -s/80 := by
    dsimp [t]; nlinarith [mul_le_mul_of_nonneg_right log_tilt.1 hs]
  nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (n:ℝ))]

/-- Above the threshold the negative-mask tail is exponentially small in ns. -/
theorem mask_false_negative {p s : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : 0 ≤ s) (hsp : s ≤ p)
    (n : ℕ) :
    bin p n (fun j => if (j:ℝ) ≤ (3/4:ℝ)*s*n then 1 else 0) ≤ exp (-(n:ℝ)*s/80) := by
  let t := -log (5/4)
  have ht : t ≤ 0 := by dsimp [t]; linarith [log_tilt.1]
  have h := bin_exp_tail p t (t*((3/4:ℝ)*s*n)) hp hp' n
    (fun j => (j:ℝ) ≤ (3/4:ℝ)*s*n) (fun j hj => mul_le_mul_of_nonpos_left hj ht)
  refine h.trans (exp_le_exp.mpr ?_)
  have he : exp t = 4/5 := by dsimp [t]; rw [exp_neg, exp_log (by norm_num)]; norm_num
  rw [he]
  have hc : p*(4/5-1)-t*(3/4*s) ≤ -s/80 := by
    dsimp [t]; nlinarith [mul_le_mul_of_nonneg_right log_tilt.2 hs]
  nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (n:ℝ))]

/-- Each high neighbor seeds and marks a specified row independently. Even if the
probabilities differ, the survival probability after h high neighbors is exponentially small. -/
theorem seeded_survival (q D s h : ℝ) (hD : 0 < D) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hh : s/8 ≤ h) (seedMark : ℝ) (hm : s*q/(4*D^2) ≤ seedMark) :
    exp (-h*seedMark) ≤ exp (-q*s^2/(32*D^2)) := by
  apply exp_le_exp.mpr
  have hh' : 0 ≤ h := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hm hh'
  have h₂ := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ s*q/(4*D^2))
  have hbound := h₂.trans h₁
  calc
    -h*seedMark = -(h*seedMark) := by ring
    _ ≤ -(s/8*(s*q/(4*D^2))) := neg_le_neg hbound
    _ = _ := by ring

/-- A second-pass positive column with at most s/8 old-positive errors is paid for
by its remaining old-negative errors. The sum is valid for arbitrary subgraphs. -/
theorem reverse_positive_charge (cols : Finset ℕ) (b z : ℕ → ℕ) (s : ℕ)
    (hpos : ∀ v ∈ cols, s ≤ 2*b v) (hov : ∀ v ∈ cols, 8*b v ≤ 8*z v+s) :
    3*(∑ v ∈ cols, b v) ≤ 4*(∑ v ∈ cols, z v) := by
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun v hv => by have := hpos v hv; have := hov v hv; omega

end OptimalSorting.Screening
