import OptimalSorting.OrdinaryRates

namespace OptimalSorting.PairParameters
open Incidences.Array Finset Real Phases

def sparseMaskConstant := 2240*512+1

theorem sparse_mask_count {n D M : ℕ} (hM : 0 < M) (hd : 512*M ≤ D) (hL : 0 < L n) :
    maskDraws n D (seedQuota D M) ≤ sparseMaskConstant*M*L n := by
  let s := seedQuota D M
  have hq : D ≤ 512*M*s := seed_quota_lower hM hd
  have hs : 0 < s := by change 0 < D/(256*M); exact Nat.div_pos (by omega) (by positivity)
  have h₁ := maskDraws_upper n D s
  have h₂ := Nat.mul_le_mul_right (2240*L n) hq
  have h₃ := Nat.mul_le_mul_left s (Nat.mul_pos hM hL)
  apply Nat.le_of_mul_le_mul_left (c := s) _ hs
  unfold sparseMaskConstant
  nlinarith only [h₁,h₂,h₃]

theorem sparse_quota {D q M : ℕ} (hq : 0 < q) (hM : q ≤ M) (hd : 512*M ≤ D) :
    0 < seedQuota D M ∧ seedQuota D M ≤ D/(128*q) ∧ q*(D/(128*q)+1) ≤ D := by
  have hm : 0 < M := hq.trans_le hM
  have ht := Nat.mul_div_le D (128*q)
  change 128*q*(D/(128*q)) ≤ D at ht
  refine ⟨Nat.div_pos (by omega) (by positivity),Nat.div_le_div_left (by omega) (by positivity),?_⟩
  have hq' := (Nat.mul_le_mul_left 512 hM).trans hd
  nlinarith

theorem sparse_loss_bound {n D q M : ℕ} (hq : 0 < q) (hqM : q ≤ M) (hd : 512*M ≤ D)
    (hDn : D ≤ n) (W : ℕ) :
    let K := (2*n) ⌈/⌉ (D/(128*q)+1)
    (7/3:ℝ)*lossBound (padding n D) (2*n) K W ≤
      180000*(n:ℝ)*q*log (2+W/((n:ℝ)*q)) := by
  let t := D/(128*q)
  let K := (2*n) ⌈/⌉ (t+1)
  have hw : 0 < D := by omega
  obtain ⟨_,hi,hK⟩ := star_budget (n := n) (show 0 < 128*q by positivity) hw hDn
  have hc : 2*n ≤ (t+1)*K := (ceilDiv_le_iff_le_mul (Nat.succ_pos t)).mp le_rfl
  have hlow := Nat.mul_le_mul_right K (sparse_quota hq hqM hd).2.2
  change q*(t+1)*K ≤ D*K at hlow
  have hlow' : n*q ≤ D*K := by nlinarith only [Nat.mul_le_mul_left q hc,hlow,show 0 ≤ n*q by omega]
  have hlowR : (n:ℝ)*q ≤ D*K := by exact_mod_cast hlow'
  have hhi : (D:ℝ)*K ≤ 512*n*q := by
    have hh : D*K ≤ 4*n*(128*q) := hi; exact_mod_cast (hh.trans_eq (by ring : 4*n*(128*q) = 512*n*q))
  have hn : 1 ≤ n := hw.trans_le hDn
  have h := padded_loss (n := n) (u := 1) (D := D) (K := K) (by decide) hn hw hK W
  simp only [trials,ceilDiv_one,Nat.cast_one,one_mul] at h
  have hl : log (2+W/((D:ℝ)*K)) ≤ log (2+W/((n:ℝ)*q)) := by
    apply log_le_log (by positivity); gcongr
  have hlog : 0 ≤ log (2+W/((D:ℝ)*K)) := log_nonneg (by linarith [show 0 ≤ W/((D:ℝ)*K) by positivity])
  have hh := mul_le_mul hhi hl hlog (by positivity)
  have hpos : 0 ≤ (n:ℝ)*q*log (2+W/((n:ℝ)*q)) := by have hh' := hlog.trans hl; positivity
  change (7/3:ℝ)*lossBound (padding n D) (2*n) K W ≤ _
  linarith only [h,hh,hpos]

theorem sparse_sample_cost {n D M : ℕ} (hM : 0 < M) (hd : 512*M ≤ D) (hn : 0 < n)
    (hL : 0 < L n) (hbudget : M^2*L n ≤ D) (W : ℕ) :
    let s := seedQuota D M
    let k := maskDraws n D s
    sampleCost (padding n D) (2*n) k W (W*s*D) ≤ 2*n+(2+sparseMaskConstant:ℝ)*(W/(M:ℝ)) := by
  let s := seedQuota D M
  let k := maskDraws n D s
  let P := padding n D
  have hD : 0 < D := by omega
  have hp : (P.card:ℝ) = 2*n*D := by simp [P,padding]
  have hdraw : expectedDraws P (2*n) W = W/(D:ℝ) := by unfold expectedDraws; rw [hp]; push_cast; field_simp
  have hpair : (((2*n:ℕ):ℝ))^2/(P.card:ℝ)^2*(W*s*D:ℕ) = s*(W/(D:ℝ)) := by rw [hp]; push_cast; field_simp
  have hk := sparse_mask_count hM hd hL
  have hkR : (k:ℝ)*M ≤ sparseMaskConstant*D := by
    have h1 := Nat.mul_le_mul_right M hk
    have h2 := Nat.mul_le_mul_left sparseMaskConstant hbudget
    exact_mod_cast (show k*M ≤ sparseMaskConstant*D by change k*M ≤ _ at h1; nlinarith only [h1,h2])
  have hs : (s:ℝ)*M ≤ D := by
    have hh := Nat.div_mul_le_self D (256*M)
    change ((D/(256*M):ℕ):ℝ)*M ≤ D
    exact_mod_cast (show D/(256*M)*M ≤ D by nlinarith only [hh,show 0 ≤ D/(256*M)*M by omega])
  have hsm : (s:ℝ)*(W/D:ℝ) ≤ W/M := by
    rw [← mul_div_assoc]; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ W)]
  have hkm : (k:ℝ)*(W/D:ℝ) ≤ sparseMaskConstant*(W/M:ℝ) := by
    rw [← mul_div_assoc,← mul_div_assoc]; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hkR (by positivity : (0:ℝ) ≤ W)]
  have hbase : (W/(D:ℝ)) ≤ W/M := div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast (show M ≤ D by omega))
  change sampleCost P (2*n) k W (W*s*D) ≤ _
  rw [sampleCost,hdraw,hpair]; push_cast; linarith only [hsm,hkm,hbase]

end OptimalSorting.PairParameters
