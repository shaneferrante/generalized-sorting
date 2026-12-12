import OptimalSorting.Phases
import Mathlib.Analysis.Complex.ExponentialBounds

namespace OptimalSorting.PairParameters
open Real Phases

def ordinaryDivisor : ℕ := 65536
def flagDraws : ℕ := 64*96*80*(2*ordinaryDivisor)
def maskDraws (n D s : ℕ) := (2240*D*L n) ⌈/⌉ s
def seedDraws (n M : ℕ) := (32*512^2*28)*M^2*L n
def seedQuota (D M : ℕ) := D/(256*M)

noncomputable def rare (n : ℕ) : ℝ := 1/(n+2:ℝ)^28

theorem exp_tail (n : ℕ) : exp (-(28:ℝ)*L n) ≤ rare n := by
  have hg : (n+2:ℝ) ≤ (2:ℝ)^(L n) := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n+2)
  have he : (2:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he (L n)
  have ht := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ n+2) (hg.trans hb) 28
  rw [show -(28:ℝ)*L n = -((28:ℝ)*((L n:ℝ)*1)) by ring,exp_neg,← one_div]
  unfold rare
  apply one_div_le_one_div_of_le (by positivity)
  rw [← exp_nat_mul,← exp_nat_mul] at ht
  exact ht

theorem mask_tail (n D s : ℕ) (hD : 0 < D) (hs : 0 < s) :
    exp (-(maskDraws n D s:ℝ)*(s/(D:ℝ))/80) ≤ rare n := by
  have hdiv : 2240*D*L n ≤ s*maskDraws n D s := (ceilDiv_le_iff_le_mul hs).mp le_rfl
  have hv : (2240:ℝ)*D*L n ≤ s*(maskDraws n D s:ℝ) := by exact_mod_cast hdiv
  apply (exp_le_exp.mpr _).trans (exp_tail n)
  rw [show -(maskDraws n D s:ℝ)*(s/(D:ℝ))/80 = -((s*(maskDraws n D s:ℝ))/(80*D)) by ring]
  have h := (le_div_iff₀ (show 0 < 80*(D:ℝ) by positivity)).mpr
    (show 28*(L n:ℝ)*(80*D) ≤ s*(maskDraws n D s:ℝ) by nlinarith only [hv])
  linarith

/-- The fixed flag sample works uniformly for every active ordinary density. -/
theorem flag_tail (D : ℕ) (hD : 2*ordinaryDivisor ≤ D) :
    exp (-(flagDraws:ℝ)*((D/ordinaryDivisor:ℕ)/(96*D:ℝ))/80) ≤ 1/(2:ℝ)^64 := by
  have ht : D ≤ 2*ordinaryDivisor*(D/ordinaryDivisor) := by unfold ordinaryDivisor at *; omega
  have ht' : (D:ℝ) ≤ (2*ordinaryDivisor:ℝ)*((D/ordinaryDivisor:ℕ):ℝ) := by exact_mod_cast ht
  have hd : 0 < D := by unfold ordinaryDivisor at hD; omega
  have h64 : (64:ℝ) ≤ (flagDraws:ℝ)*((D/ordinaryDivisor:ℕ)/(96*D:ℝ))/80 := by
    rw [show (flagDraws:ℝ)*((D/ordinaryDivisor:ℕ)/(96*D:ℝ))/80 =
      ((flagDraws:ℝ)*(D/ordinaryDivisor:ℕ))/(7680*D) by ring]
    apply (le_div_iff₀ (by positivity)).mpr
    unfold flagDraws; push_cast; nlinarith only [ht']
  calc
    _ ≤ exp (-(64:ℝ)) := exp_le_exp.mpr (by linarith)
    _ = 1/(exp 1)^64 := by rw [show (64:ℝ) = (64:ℕ)*1 by norm_num,exp_neg,exp_nat_mul,one_div]
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 64)

theorem ordinary_row_tail (n D : ℕ) (hD : 2*ordinaryDivisor ≤ D)
    (hL : 896*L n ≤ D/ordinaryDivisor) :
    let t := D/ordinaryDivisor
    let ε := exp (-(flagDraws:ℝ)*(t/(96*D:ℝ))/80)
    exp (D*ε - log 2*(t/8:ℝ)) ≤ rare n := by
  let t := D/ordinaryDivisor
  have ht : D ≤ 2*ordinaryDivisor*t := by dsimp [t]; unfold ordinaryDivisor at *; omega
  have ht' : (D:ℝ) ≤ 131072*t := by exact_mod_cast ht
  have hL' : (896:ℝ)*L n ≤ t := by exact_mod_cast hL
  have hε := mul_le_mul_of_nonneg_left (flag_tail D hD) (by positivity : (0:ℝ) ≤ D)
  have h₂ := mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ log 2 by linarith [log_two_gt_d9])
    (by positivity : (0:ℝ) ≤ t/8)
  dsimp only; apply (exp_le_exp.mpr _).trans (exp_tail n)
  change (D:ℝ)*exp (-(flagDraws:ℝ)*(t/(96*D:ℝ))/80) - log 2*(t/8:ℝ) ≤ _
  change (D:ℝ)*exp (-(flagDraws:ℝ)*(t/(96*D:ℝ))/80) ≤ D*(1/(2:ℝ)^64) at hε
  have hh : (D:ℝ)*(1/(2:ℝ)^64) ≤ (t:ℝ)/32 := calc
    _ ≤ D*(1/4194304:ℝ) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ ≤ _ := by linarith only [ht']
  have hsmall := hε.trans hh
  linarith only [hsmall,hL',h₂]

theorem seed_quota_lower {D M : ℕ} (hM : 0 < M) (hD : 512*M ≤ D) :
    D ≤ 512*M*seedQuota D M := by
  have hdiv : 0 < 256*M := by positivity
  have hs : 1 ≤ D/(256*M) := Nat.div_pos (by omega) hdiv
  have hmul := Nat.mul_le_mul_left (256*M) hs
  have hh := Nat.div_add_mod D (256*M)
  have hm := Nat.mod_lt D hdiv
  unfold seedQuota; nlinarith

theorem seed_row_tail (n D M : ℕ) (hM : 0 < M) (hD : 512*M ≤ D) :
    exp (-(seedDraws n M:ℝ)*(seedQuota D M:ℝ)^2/(32*(D:ℝ)^2)) ≤ rare n := by
  have hd : 0 < D := by omega
  have hsq : (D:ℝ)^2 ≤ ((512:ℝ)*M*(seedQuota D M:ℝ))^2 := by
    exact_mod_cast Nat.pow_le_pow_left (seed_quota_lower hM hD) 2
  have hbudget : 28*(L n:ℝ)*(32*(D:ℝ)^2) ≤ (seedDraws n M:ℝ)*(seedQuota D M:ℝ)^2 := by
    unfold seedDraws; push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (896:ℝ)*L n)]
  have h := (le_div_iff₀ (show 0 < 32*(D:ℝ)^2 by positivity)).mpr hbudget
  apply (exp_le_exp.mpr _).trans (exp_tail n)
  rw [show -(seedDraws n M:ℝ)*(seedQuota D M:ℝ)^2/(32*(D:ℝ)^2) =
    -((seedDraws n M:ℝ)*(seedQuota D M:ℝ)^2/(32*(D:ℝ)^2)) by ring]
  linarith

end OptimalSorting.PairParameters
