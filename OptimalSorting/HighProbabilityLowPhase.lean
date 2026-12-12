import OptimalSorting.HighProbabilityRounds

namespace OptimalSorting.HighProbability
open Model FiniteProgram Finset Partial PairParameters Phases Real
variable {n : ℕ} {G : Graph n}

def bandStop (l i : ℕ) := l*max (2^32) (2^(8*i))
def bandCount (l : ℕ) := Nat.log 2 l /8+1
def bandErrors (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => l ⌈/⌉ (2^k) + bandErrors l k

theorem band_entry {l : ℕ} (hl : 1 ≤ l) :
    l^2 ≤ bandStop l (bandCount l) ∧ bandCount l ≤ l := by
  have power := (Nat.lt_pow_succ_log_self (by decide : 1<2) l).le
  have exp : Nat.log 2 l+1 ≤ 8*(bandCount l) := by unfold bandCount; omega
  have up : l ≤ 2^(8*bandCount l) := power.trans (Nat.pow_le_pow_right (by decide) exp)
  constructor
  · rw [sq]; exact Nat.mul_le_mul_left _ (up.trans (le_max_right ..))
  · have small := Nat.log_lt_of_lt_pow (b := 2) (x := l) (y := l) (by omega) (Nat.lt_two_pow_self)
    unfold bandCount; omega

theorem band_error_sum (l k : ℕ) : bandErrors l k ≤ k+2*l := by
  have more : (bandErrors l k:ℝ) ≤ k+2*(l:ℝ)*(1-1/(2:ℝ)^k) := by
    induction k with
    | zero => simp [bandErrors]
    | succ k ih =>
      have pos : 0 < 2^k := by positivity
      have hc : l ⌈/⌉ 2^k ≤ l/2^k+1 := by
        rw [Nat.ceilDiv_eq_add_pred_div]
        exact (Nat.div_le_div_right (show l+2^k-1 ≤ l+1*2^k by omega)).trans (by simp [pos])
      have hd : ((l/2^k:ℕ):ℝ) ≤ (l:ℝ)/(2:ℝ)^k := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self l (2^k))
      have hz : ((l ⌈/⌉ 2^k:ℕ):ℝ) ≤ ((l/2^k:ℕ):ℝ)+1 := by exact_mod_cast hc
      rw [bandErrors,Nat.cast_add,Nat.cast_succ,pow_succ]
      have eq : (l:ℝ)/(2:ℝ)^k+2*l*(1-1/(2:ℝ)^k) = 2*l*(1-1/((2:ℝ)^k*2)) := by ring
      linarith
  exact_mod_cast more.trans (show (k:ℝ)+2*(l:ℝ)*(1-1/(2:ℝ)^k) ≤ k+2*l by
    linarith only [show 0 ≤ 2*(l:ℝ)*(1/(2:ℝ)^k) by positivity])

def lowPick (F : Finset (Edge G)) := runCall (validated F (lowCandidate F) (lowBudget n)
  (lowAllowance n (F.card ⌈/⌉ n)))

def bands : ℕ → Prediction G → PredictPlan G (Prediction G)
  | 0,p => .done p
  | k+1,p => (roundsPlan lowPick (bandStop (L n) k) 64 p).bind (bands k)

theorem bands_capped (k : ℕ) (p : Prediction G) : RetryPlan.Capped (callFactor*n) (bands k p) := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih => exact RetryPlan.capped_bind _ _ _ (rounds_capped _ _ _ _ (fun _ => call_capped _)) ih

private theorem band_scale {D l i : ℕ} (hl : 0 < l) (high : bandStop l i < D) : 2^i ≤ lowScale D l := by
  have lo : l*2^(8*i) ≤ D := (Nat.mul_le_mul_left _ (le_max_right ..)).trans high.le
  have log : 8*i ≤ Nat.log 2 (D/l) := (Nat.le_log_iff_pow_le (by decide) (by
    have := (Nat.le_div_iff_mul_le hl).mpr ((Nat.mul_comm ..).le.trans lo)
    have := Nat.two_pow_pos (8*i); omega)).mpr <|
      (Nat.le_div_iff_mul_le hl).mpr ((Nat.mul_comm ..).le.trans lo)
  exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : i ≤ Nat.log 2 (D/l)/8)

private theorem stop_step (l k : ℕ) : bandStop l (k+1) ≤ 256*bandStop l k := by
  have base : 2^32 ≤ 256*max (2^32) (2^(8*k)) := (le_max_left ..).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 256))
  have pw : 2^(8*(k+1)) ≤ 256*max (2^32) (2^(8*k)) := calc
    _ = 256*2^(8*k) := by rw [Nat.mul_add,pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (le_max_right ..)
  exact (Nat.mul_le_mul_left l (max_le base pw)).trans_eq (by unfold bandStop; ring)

theorem bands_valid (h : Hidden G) (F : Finset (Edge G)) (p : Prediction G) (k : ℕ)
    (hn : 2 ≤ n) (large : (L n)^3 ≤ n) (hp : p.pending ⊆ F)
    (size : p.pending.card ≤ n*(L n)^2) (entry : p.pending.card ≤ n*bandStop (L n) k) :
    RetryPlan.Valid h (rare n) (fun z => z.pending ⊆ p.pending ∧ z.pending.card ≤ n*(2^32*L n) ∧
      mistakes h F z ≤ mistakes h F p+64*256*lowErrorFactor*n*bandErrors (L n) k) (64*k) (bands k p) := by
  let l := L n
  have hl := two_le_L hn
  have lp : 0 < l := by dsimp [l]; omega
  have np : 0 < n := by omega
  induction k generalizing p with
  | zero =>
    apply RetryPlan.Valid.done
    refine ⟨Subset.refl _,?_,by simp [bandErrors]⟩
    simpa [bandStop,Nat.mul_comm (L n)] using entry
  | succ k ih =>
    let E := 256*lowErrorFactor*n*(l ⌈/⌉ 2^k)
    have good (U : Finset (Edge G)) (sub : U ⊆ p.pending) (big : n*bandStop l k < U.card) :
        RetryPlan.Valid h (rare n) (accepted h U E) 1 (lowPick U) := by
      let D := U.card ⌈/⌉ n
      have above : bandStop l k < D := Nat.lt_of_not_ge (fun le => big.not_ge ((ceilDiv_le_iff_le_mul np).mp le))
      have active : 2^32*l ≤ D := (Nat.mul_comm ..).le.trans ((Nat.mul_le_mul_left _ (le_max_left ..)).trans above.le)
      have maxD := (ceilDiv_le_iff_le_mul np).mpr ((card_le_card sub).trans size)
      have allowed : l ⌈/⌉ lowScale D l ≤ l ⌈/⌉ 2^k := by
        have pos : 0 < 2^k := by positivity
        have sb := band_scale lp above
        apply (ceilDiv_le_iff_le_mul (pos.trans_le sb)).mpr
        exact ((ceilDiv_le_iff_le_mul pos).mp le_rfl).trans (Nat.mul_le_mul_right _ sb)
      apply RetryPlan.valid_mono (low_call h U hn active maxD large)
      rintro z ⟨zs,zv,ze⟩
      exact ⟨zs,zv,ze.trans (Nat.mul_le_mul_left _ allowed)⟩
    have front := rounds_valid h F p hp lowPick (bandStop l k) 64 E good
    rw [show 64*(k+1) = 64+64*k by ring,bands]
    apply RetryPlan.valid_bind front _ _ (fun z hz => ?_)
    have nextSize := (card_le_card hz.1).trans size
    have nextEntry : z.pending.card ≤ n*bandStop l k := by
      have v := entry.trans ((Nat.mul_le_mul_left n (stop_step l k)).trans_eq (by ring : n*(256*bandStop l k)=256*(n*bandStop l k)))
      have vr : (p.pending.card:ℝ) ≤ 256*(n*bandStop l k:ℝ) := by exact_mod_cast v
      have prob : (7/8:ℝ)^64 ≤ 1/256 := by norm_num
      have cost := mul_le_mul vr prob (by positivity) (by positivity)
      have paid := hz.2.1.trans (max_le le_rfl (cost.trans_eq (by ring)))
      exact_mod_cast paid
    have rear := ih z (hz.1.trans hp) nextSize nextEntry
    apply RetryPlan.valid_mono rear
    rintro out ⟨os,ov,oe⟩
    refine ⟨os.trans hz.1,ov,?_⟩
    have merged := oe.trans (Nat.add_le_add_right hz.2.2 _)
    exact merged.trans_eq (by rw [bandErrors]; dsimp only [E,l]; ring)

end OptimalSorting.HighProbability
