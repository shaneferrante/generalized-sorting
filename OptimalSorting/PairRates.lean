import OptimalSorting.PairBounds
import OptimalSorting.PairParameters
import OptimalSorting.Envelopes

namespace OptimalSorting.PairParameters
open Finset Real Incidences.Array

/-- Sampling a padded slot needs only an integer reciprocal rate. The public
denominator is at most n, so every call makes at least one draw. -/
def trials (n u : ℕ) := (2*n) ⌈/⌉ u

theorem trials_bounds {n u : ℕ} (hu : 0 < u) (hun : u ≤ n) :
    2*n ≤ u*trials n u ∧ u*trials n u ≤ 3*n ∧ 0 < trials n u := by
  have h₁ : 2*n ≤ u*trials n u := (ceilDiv_le_iff_le_mul hu).mp le_rfl
  have h₂ : u*trials n u ≤ 2*n+u := by
    rw [trials,Nat.ceilDiv_eq_add_pred_div,Nat.mul_comm]
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  exact ⟨h₁,by omega,by by_contra! hf; rw [show trials n u = 0 by omega,mul_zero] at h₁; omega⟩

def padding (n D : ℕ) := range (2*n*D)

theorem slots_subset_padding {n : ℕ} {G : Model.Graph n} (a : Incidences.Array G)
    (hn : a.edges.length ≤ n*a.width) : a.allSlots ⊆ padding n a.width :=
  range_mono (hn.trans (by rw [mul_assoc]; omega))

/-- Each active quota makes DK comparable to n times its divisor, using the
same selection cap as the physical search. -/
theorem star_budget {n D b : ℕ} (hb : 0 < b) (hD : 0 < D) (hDn : D ≤ n) :
    let t := D/b
    let K := (2*n) ⌈/⌉ (t+1)
    n ≤ D*K ∧ D*K ≤ 4*n*b ∧ 0 < K := by
  let t := D/b
  let K := (2*n) ⌈/⌉ (t+1)
  have ht : t ≤ D := Nat.div_le_self .. 
  have hh : 2*n ≤ (t+1)*K := (ceilDiv_le_iff_le_mul (Nat.succ_pos t)).mp le_rfl
  have hk : (t+1)*K ≤ 2*n+(t+1) := by
    dsimp only [K]; rw [Nat.ceilDiv_eq_add_pred_div,Nat.mul_comm]
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hD' : D ≤ (t+1)*b := by
    have he := Nat.div_add_mod D b
    have hm := Nat.mod_lt D hb
    change D ≤ (D/b+1)*b; rw [Nat.add_mul,one_mul,Nat.mul_comm (D/b) b]; omega
  have ha := Nat.mul_le_mul_right K (show t+1 ≤ 2*D by omega)
  have hc := Nat.mul_le_mul_right K hD'
  have hd := Nat.mul_le_mul_right b (hk.trans (show 2*n+(t+1) ≤ 4*n by omega))
  change n ≤ D*K ∧ D*K ≤ 4*n*b ∧ 0 < K
  refine ⟨by nlinarith only [hh,ha],by nlinarith only [hc,hd],?_⟩
  by_contra! h0; rw [show K = 0 by omega,mul_zero] at hh; omega

theorem maskDraws_upper (n D s : ℕ) :
    s*maskDraws n D s ≤ 2240*D*Phases.L n+s := by
  rw [maskDraws,Nat.ceilDiv_eq_add_pred_div,Nat.mul_comm]
  exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

/-- Scale the finite witness bound to an integer reciprocal rate. This keeps the
logarithm in W/(uDK), including small or zero mistake counts. -/
theorem padded_loss {n D u K : ℕ} (hu : 0 < u) (hun : u ≤ n) (hD : 0 < D) (hK : 0 < K) (M : ℕ) :
    lossBound (padding n D) (trials n u) K M ≤
      140*((u:ℝ)*D*K)*log (2+M/((u:ℝ)*D*K)) := by
  let N := trials n u
  let Z := (u:ℝ)*D*K
  let P := padding n D
  have hn : 0 < n := hu.trans_le hun
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hp : (P.card:ℝ) = 2*n*D := by simp [P,padding]
  obtain ⟨hl,hh,hpos⟩ := trials_bounds hu hun
  have hl' : 2*(n:ℝ) ≤ (u:ℝ)*N := by exact_mod_cast hl
  have hh' : (u:ℝ)*N ≤ 3*n := by exact_mod_cast hh
  have hN : 0 < (N:ℝ) := by exact_mod_cast hpos
  have hprice : P.card/(N:ℝ) ≤ u*D := by
    rw [hp]; apply (div_le_iff₀ hN).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ (D:ℝ))]
  have hden : (N:ℝ)*(M/(P.card:ℝ))/K ≤ 2*(M/Z) := by
    rw [hp,show (N:ℝ)*(M/(2*n*D))/K = (N*M)/(2*n*D*K) by ring,
      show 2*(M/Z) = (2*M)/Z by ring]
    apply (div_le_div_iff₀ (by positivity) hZ).mpr
    dsimp only [Z]; nlinarith only [mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ (M:ℝ)*D*K),
      show 0 ≤ (n:ℝ)*M*D*K by positivity]
  have hx : 0 ≤ M/Z := by positivity
  have hlog : log (4+(N:ℝ)*(M/(P.card:ℝ))/K) ≤ log 2 + log (2+M/Z) :=
    (log_le_log (by positivity) (show 4+(N:ℝ)*(M/(P.card:ℝ))/K ≤ 2*(2+M/Z) by linarith)).trans_eq
      (log_mul (by norm_num) (by positivity))
  have hlog' : log 2 ≤ log (2+M/Z) := log_le_log (by norm_num) (by linarith)
  have h1 : 1+log (4+(N:ℝ)*(M/(P.card:ℝ))/K) ≤ 5*log (2+M/Z) := by
    linarith [log_two_gt_d9]
  have hfirst : 28*(P.card/(N:ℝ))*K ≤ 28*Z := by
    dsimp [Z]; nlinarith only [mul_le_mul_of_nonneg_right hprice (by positivity : 0 ≤ (K:ℝ))]
  have h0 : 0 ≤ 1+log (4+(N:ℝ)*(M/(P.card:ℝ))/K) := by
    have hx' : 0 ≤ (N:ℝ)*(M/(P.card:ℝ))/K := by positivity
    have hh := log_nonneg (show 1 ≤ 4+(N:ℝ)*(M/(P.card:ℝ))/K by linarith)
    linarith
  exact (mul_le_mul hfirst h1 h0 (by positivity)).trans_eq (by dsimp [Z]; ring)

/-- The exponents 49, 25, and 13 give computable dyadic rates for the three
ordinary pairs. The denominator is within a factor four of d^(e/98). -/
def denominator (d e : ℕ) := 2^((e*Nat.log 2 d)/98)

theorem denominator_bounds {d e : ℕ} (hd : 0 < d) (he : e ≤ 98) :
    (denominator d e:ℝ) ≤ (d:ℝ)^((e:ℝ)/98) ∧
      (d:ℝ)^((e:ℝ)/98) ≤ 4*(denominator d e:ℝ) := by
  let j := (e*Nat.log 2 d)/98
  have hlow : 98*j ≤ e*Nat.log 2 d := Nat.mul_div_le .. 
  have hhi : e*Nat.log 2 d ≤ 98*j+98 := by
    have hh := Nat.div_add_mod (e*Nat.log 2 d) 98; have hm := Nat.mod_lt (e*Nat.log 2 d) (by decide : 0<98)
    dsimp only [j]; omega
  have hlo : (denominator d e)^98 ≤ d^e := calc
    _ = 2^(98*j) := by dsimp [denominator,j]; rw [← pow_mul,Nat.mul_comm]
    _ ≤ 2^(e*Nat.log 2 d) := Nat.pow_le_pow_right (by decide) hlow
    _ = (2^(Nat.log 2 d))^e := by rw [← pow_mul,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hd.ne') e
  have hupper : d^e ≤ (4*denominator d e)^98 := calc
    _ ≤ (2^(Nat.log 2 d+1))^e := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) d).le e
    _ = 2^(e*Nat.log 2 d+e) := by rw [← pow_mul]; congr 1; ring
    _ ≤ 2^(98*j+196) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (4*denominator d e)^98 := by
      rw [pow_add,mul_pow,show (4:ℕ)^98 = 2^196 from rfl]
      dsimp [denominator,j]; rw [← pow_mul,Nat.mul_comm 98]; exact Nat.mul_comm .. 
  have hpow : ((d:ℝ)^((e:ℝ)/98))^(98:ℕ) = (d:ℝ)^e := by
    rw [← rpow_natCast,← rpow_mul (by positivity),show (e:ℝ)/98*(98:ℕ) = e by push_cast; ring,rpow_natCast]
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (98:ℕ) ≠ 0) (by positivity)
    rw [hpow]; exact_mod_cast hlo
  · apply le_of_pow_le_pow_left₀ (by decide : (98:ℕ) ≠ 0) (by positivity)
    rw [hpow]; exact_mod_cast hupper

end OptimalSorting.PairParameters
