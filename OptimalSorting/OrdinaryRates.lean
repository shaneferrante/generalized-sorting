import OptimalSorting.CallBounds

namespace OptimalSorting.PairParameters
open Finset Incidences.Array Real Phases
variable {n D u : ℕ}

def ordinaryMaskConstant := 4480*ordinaryDivisor+1

theorem width_quota (hD : 2*ordinaryDivisor ≤ D) :
    0 < D/ordinaryDivisor ∧ D ≤ 2*ordinaryDivisor*(D/ordinaryDivisor) := by
  unfold ordinaryDivisor at *; omega

theorem ordinary_masks (hD : 2*ordinaryDivisor ≤ D) (hL : 0 < L n) :
    maskDraws n D (D/ordinaryDivisor) ≤ ordinaryMaskConstant*L n := by
  let s := D/ordinaryDivisor
  obtain ⟨hs,hq⟩ := width_quota hD
  have h₁ := maskDraws_upper n D s
  have h₂ := Nat.mul_le_mul_right (2240*L n) hq
  have h₃ := Nat.mul_le_mul_left s hL
  apply Nat.le_of_mul_le_mul_left (c := s) _ hs
  unfold ordinaryMaskConstant
  change D ≤ 2*ordinaryDivisor*s at hq
  change D*(2240*L n) ≤ (2*ordinaryDivisor*s)*(2240*L n) at h₂
  nlinarith only [h₁,h₂,h₃]

theorem rare_volume (n : ℕ) :
    (n:ℝ)^2*(6*n*rare n) ≤ 1 := by
  unfold rare
  have hpos : (0:ℝ) < (n+2:ℝ)^28 := by positivity
  rw [show (n:ℝ)^2*(6*n*(1/(n+2:ℝ)^28)) = (6*(n:ℝ)^3)/(n+2:ℝ)^28 by ring]
  apply (div_le_one hpos).mpr
  calc
    _ ≤ (n+2:ℝ)^4* (n+2:ℝ)^3 := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show (2:ℝ) ≤ n+2 by linarith [show 0 ≤ (n:ℝ) by positivity]) 4
        norm_num at this; linarith
      · gcongr; linarith
    _ = (n+2:ℝ)^7 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith [show 0 ≤ (n:ℝ) by positivity]) (by decide)

theorem padded_intensity (hu : 0 < u) (hun : u ≤ n) (hD : 0 < D) :
    (trials n u:ℝ)/(padding n D).card ≤ 2/((u:ℝ)*D) := by
  have hn := hu.trans_le hun
  have hh : (u:ℝ)*trials n u ≤ 3*n := by exact_mod_cast (trials_bounds hu hun).2.1
  simp only [padding,card_range,Nat.cast_mul,Nat.cast_ofNat]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (D:ℝ)),show 0 ≤ (n:ℝ)*D by positivity]

theorem ordinary_sample_cost (hu : 0 < u) (hun : u ≤ n) (hD : 2*ordinaryDivisor ≤ D) (hL : 0 < L n)
    (M : ℕ) :
    let P := padding n D
    let N := trials n u
    let k := maskDraws n D (D/ordinaryDivisor)
    sampleCost P N k M (M*D^2) ≤ 3*n + 4*(M/(u:ℝ)^2) +
      (2+2*ordinaryMaskConstant:ℝ)*L n*(M/((u:ℝ)*D)) := by
  let P := padding n D
  let N := trials n u
  let k := maskDraws n D (D/ordinaryDivisor)
  have hd : 0 < D := by unfold ordinaryDivisor at hD; omega
  have hD' : (D:ℝ) ≠ 0 := by positivity
  have hu' : (u:ℝ) ≠ 0 := by positivity
  have hint : (N:ℝ)/P.card ≤ 2/((u:ℝ)*D) := padded_intensity hu hun hd
  have hN : (N:ℝ) ≤ 3*n := by
    have h := (trials_bounds hu hun).2.1
    have h1 := Nat.mul_le_mul_right N hu
    exact_mod_cast (show N ≤ 3*n by change u*N ≤ 3*n at h; omega)
  let z := M/((u:ℝ)*D)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hm : expectedDraws P N M ≤ 2*z := calc
    _ = ((N:ℝ)/P.card)*M := by unfold expectedDraws; ring
    _ ≤ (2/((u:ℝ)*D))*M := by gcongr
    _ = _ := by dsimp [z]; ring
  have hx : (N:ℝ)^2/(P.card:ℝ)^2*(M*D^2:ℕ) ≤ 4*(M/(u:ℝ)^2) := calc
    _ = ((N:ℝ)/P.card)^2*((M:ℝ)*D^2) := by push_cast; ring
    _ ≤ (2/((u:ℝ)*D))^2*((M:ℝ)*D^2) := by gcongr
    _ = _ := by field_simp; ring
  have hk : (k:ℝ) ≤ ordinaryMaskConstant*L n := by exact_mod_cast ordinary_masks hD hL
  have hm' := mul_le_mul hk hm (by unfold expectedDraws; positivity) (by positivity : 0 ≤ (ordinaryMaskConstant:ℝ)*L n)
  have hz' := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ L n by exact_mod_cast hL) hz
  change expectedDraws P N M + _ + N + k*expectedDraws P N M ≤ 3*n+4*(M/(u:ℝ)^2)+(2+2*ordinaryMaskConstant:ℝ)*L n*z
  linarith only [hm,hx,hN,hm',hz']

theorem fixed_loss_bound (hu : 0 < u) (hun : u ≤ n) (hD : 0 < D) (hDn : D ≤ n) (M : ℕ) :
    let K := (2*n) ⌈/⌉ (D/ordinaryDivisor+1)
    (7/3:ℝ)*lossBound (padding n D) (trials n u) K M ≤
      1400*ordinaryDivisor*(n:ℝ)*u*Real.log (2+M/((u:ℝ)*n)) := by
  let K := (2*n) ⌈/⌉ (D/ordinaryDivisor+1)
  obtain ⟨hlo,hhi,hK⟩ := star_budget (show 0 < ordinaryDivisor by decide) hD hDn
  have h1 : (n:ℝ) ≤ (D:ℝ)*K := by exact_mod_cast hlo
  have h2 : (D:ℝ)*K ≤ 4*n*ordinaryDivisor := by exact_mod_cast hhi
  have h3 := padded_loss (K := K) hu hun hD hK M
  have hn := hu.trans_le hun
  have hl : log (2+M/((u:ℝ)*D*K)) ≤ log (2+M/((u:ℝ)*n)) := by
    apply log_le_log (by positivity)
    apply add_le_add_left
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [mul_assoc]; gcongr
  have hz : 0 ≤ log (2+M/((u:ℝ)*D*K)) :=
    log_nonneg (by linarith [show 0 ≤ M/((u:ℝ)*D*K) by positivity])
  have hb : 140*((u:ℝ)*D*K) ≤ 560*ordinaryDivisor*n*u := by
    nlinarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (u:ℝ))]
  have hh := mul_le_mul hb hl hz (by positivity)
  have hz' : 0 ≤ (ordinaryDivisor:ℝ)*n*u*log (2+M/((u:ℝ)*n)) := by
    have := hz.trans hl; positivity
  linarith only [h3,hh,hz']

end OptimalSorting.PairParameters
