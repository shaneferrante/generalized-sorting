import OptimalSorting.DoubleSample
import Mathlib.Analysis.Complex.ExponentialBounds

namespace OptimalSorting.Coarse
open Finset SampleCount Real

theorem traces_are_patterns {α : Type*} [Fintype α] [DecidableEq α] {n m : ℕ}
    (u v : α → Fin n) (w : Pair m α) :
    (patterns u v).image (trace w) =
      patterns (fun j : Fin m × Bool => u (entry w j.1 j.2))
        (fun j : Fin m × Bool => v (entry w j.1 j.2)) := by
  unfold patterns
  rw [Finset.image_image]
  apply Finset.image_congr
  intro perm _
  ext j
  simp [trace]

private theorem choose_half_mono {j d N : ℕ} (hj : j ≤ d) (hd : d ≤ N/2) :
    N.choose j ≤ N.choose d := by
  induction hj using Nat.decreasingInduction with
  | self => rfl
  | of_succ i hi ih => exact (Nat.choose_le_succ_of_lt_half_left (hi.trans_le hd)).trans ih

theorem trace_growth (C d : ℕ) (hC : 0 < C) (hd : 0 < d) :
    ∑ j ∈ Finset.Iic d, (2*C*d).choose j ≤ (12*C)^d := by
  have hdR : 0 < (d:ℝ) := by positivity
  have hch : ((2*C*d).choose d : ℝ) ≤ ((6*C:ℕ):ℝ)^d := calc
    _ ≤ ((2*C*d:ℕ):ℝ)^d / d.factorial := Nat.choose_le_pow_div d _
    _ = ((d:ℝ)^d/d.factorial) * ((2*C:ℕ):ℝ)^d := by push_cast; rw [mul_pow]; ring
    _ ≤ exp d * ((2*C:ℕ):ℝ)^d := by
      gcongr
      exact Real.pow_div_factorial_le_exp d hdR.le d
    _ ≤ _ := by
      have he : exp (d:ℝ) = (exp 1)^d := by simp [← exp_nat_mul]
      rw [he, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) (show 0 ≤ (C:ℝ) by positivity)]
  have hNat : (2*C*d).choose d ≤ (6*C)^d := by exact_mod_cast hch
  calc
    _ ≤ ∑ _j ∈ Finset.Iic d, (6*C)^d := Finset.sum_le_sum fun j hj =>
      (choose_half_mono (Finset.mem_Iic.mp hj) (by
        rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        simpa using Nat.mul_le_mul_right d (show 1 ≤ C by omega))).trans hNat
    _ = (d+1)*(6*C)^d := by simp
    _ ≤ 2^d*(6*C)^d := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = _ := by rw [← mul_pow]; ring

def sampleSize (q n : ℕ) := 128*q^2*n

set_option maxHeartbeats 900000 in
/-- For tolerance 1/q the linear sample size is explicit. Any order consistent with
the training queries has fewer than |F|/q errors outside an event of mass at most 2q/2^n. -/
theorem consistent_sample_failure {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {n : ℕ} (u v : α → Fin (n+1)) (hne : ∀ i, u i ≠ v i) (q : ℕ) (hq : 0 < q) :
    average (fun w : Tape (sampleSize q (n+1)) α =>
      if badTraining (patterns u v) (1/(q:ℝ)) w then 1 else 0) ≤
      (2*q:ℝ)/2^(n+1) := by
  let d := n+1
  let C := 128*q^2
  let k := 64*q*d
  let m := sampleSize q d
  have hd : 0 < d := by dsimp [d]; omega
  have hC : 0 < C := by dsimp [C]; positivity
  have hm : 0 < m := by change 0 < 128*q^2*d; positivity
  have hkm : k ≤ m := by
    dsimp [k,m,sampleSize]
    exact Nat.mul_le_mul_right d (by nlinarith [Nat.mul_le_mul_left q (show 1 ≤ q by omega)])
  have hhalf : 2*(k:ℝ) ≤ m*(1/(q:ℝ)) := by
    dsimp [k,m,sampleSize]; push_cast; field_simp; norm_num
  have h := epsilon_net (patterns u v) (1/(q:ℝ)) (by positivity) hm k ((12*C)^d) hkm hhalf
    (fun w => by
      rw [traces_are_patterns]
      apply (trace_count (fun j : Fin m × Bool => u (entry w j.1 j.2))
        (fun j : Fin m × Bool => v (entry w j.1 j.2)) (fun j => hne (entry w j.1 j.2))).trans
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have he : m*2 = 2*C*d := by dsimp [m,C,sampleSize]; ring
      rw [he]
      exact (Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr (Nat.le_succ n))).trans (trace_growth C d hC hd))
  have hscale : 2*(12*C) ≤ 2^(64*q) := calc
    _ ≤ 4096*(2^q)^2 := by
      dsimp [C]
      have := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := q)).le 2
      nlinarith
    _ = 2^(12+q*2) := by rw [pow_add, pow_mul]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : 2^d * (12*C)^d ≤ (2:ℕ)^k := by
    rw [← mul_pow]
    simpa [k, pow_mul] using Nat.pow_le_pow_left hscale d
  have hpowR : (2:ℝ)^d * ((12*C)^d : ℕ) ≤ (2:ℝ)^k := by exact_mod_cast hpow
  apply h.trans
  change 2/(1/(q:ℝ))*(((12*C)^d:ℕ)/(2:ℝ)^k) ≤ (2*q:ℝ)/2^d
  have hr : (((12*C)^d:ℕ):ℝ)/2^k ≤ 1/(2:ℝ)^d := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  calc
    _ = (2*q:ℝ)*(((12*C)^d:ℕ)/(2:ℝ)^k) := by field_simp
    _ ≤ (2*q:ℝ)*(1/2^d) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

end OptimalSorting.Coarse
