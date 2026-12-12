import OptimalSorting.HighProbabilityDensePhase

namespace OptimalSorting.HighProbability
open Model FiniteProgram Finset Partial PairParameters Phases Real
variable {n : ℕ} {G : Graph n}

def roundsPlan (pick : Finset (Edge G) → PredictPlan G (Prediction G)) (stop : ℕ) :
    ℕ → Prediction G → PredictPlan G (Prediction G)
  | 0,p => .done p
  | k+1,p =>
    if n*stop < p.pending.card then
      (pick p.pending).bind fun z => roundsPlan pick stop k (Preparation.merge p z)
    else .done p

theorem rounds_capped (pick : Finset (Edge G) → PredictPlan G (Prediction G)) (stop k : ℕ)
    (p : Prediction G) (cap : ∀ f, RetryPlan.Capped (callFactor*n) (pick f)) :
    RetryPlan.Capped (callFactor*n) (roundsPlan pick stop k p) := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    rw [roundsPlan]; split
    · exact RetryPlan.capped_bind _ _ _ (cap _) (fun _ => ih _)
    · trivial

def roundsPost (h : Hidden G) (F : Finset (Edge G)) (start : Prediction G)
    (stop k e : ℕ) (v : Prediction G) : Prop :=
  v.pending ⊆ start.pending ∧
    (v.pending.card:ℝ) ≤ max (n*stop:ℝ) (start.pending.card*(7/8:ℝ)^k) ∧
    mistakes h F v ≤ mistakes h F start + k*e

theorem rounds_valid (h : Hidden G) (F : Finset (Edge G)) (p : Prediction G) (hp : p.pending ⊆ F)
    (pick : Finset (Edge G) → PredictPlan G (Prediction G)) (stop k e : ℕ)
    (good : ∀ U ⊆ p.pending, n*stop < U.card → RetryPlan.Valid h (rare n) (accepted h U e) 1 (pick U)) :
    RetryPlan.Valid h (rare n) (roundsPost h F p stop k e) k (roundsPlan pick stop k p) := by
  induction k generalizing p with
  | zero =>
    apply RetryPlan.Valid.done
    exact ⟨Subset.refl _,by simp,by simp⟩
  | succ k ih =>
    rw [roundsPlan]; split
    next high =>
      have here := good _ (Subset.refl _) high
      rw [Nat.add_comm k 1]
      apply RetryPlan.valid_bind here _ _ (fun z hz => ?_)
      let m := Preparation.merge p z
      have sub : m.pending ⊆ p.pending := inter_subset_right
      have next := ih m (sub.trans hp) (fun U hu => good U (hu.trans sub))
      apply RetryPlan.valid_mono next
      rintro out ⟨su,sv,se⟩
      refine ⟨su.trans sub,sv.trans (max_le_max_left _ ?_),?_⟩
      · have c : (m.pending.card:ℝ) ≤ z.pending.card := by exact_mod_cast card_le_card (inter_subset_left : m.pending ⊆ z.pending)
        have shrink : 8*(z.pending.card:ℝ) ≤ 7*p.pending.card := by exact_mod_cast hz.2.1
        have v := mul_le_mul_of_nonneg_right (show (m.pending.card:ℝ) ≤ p.pending.card*(7/8:ℝ) by linarith) (by positivity : 0 ≤ (7/8:ℝ)^k)
        rw [pow_add,pow_one]
        exact v.trans_eq (by ring)
      · have before := Preparation.merge_errors h F p z hp
        change mistakes h F m = _ at before
        have err := hz.2.2
        rw [add_mul,one_mul]
        omega
    next low =>
      apply RetryPlan.Valid.done
      refine ⟨Subset.refl _,?_,Nat.le_add_right ..⟩
      exact (by exact_mod_cast (Nat.le_of_not_gt low) : (p.pending.card:ℝ) ≤ n*stop).trans (le_max_left ..)

theorem rate_power (k : ℕ) : (7/8:ℝ)^(8*k) ≤ 1/(2:ℝ)^k := by
  rw [pow_mul,← one_div_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

def midCount (l : ℕ) := 8*(5000 + 9*finishCount l)
def midCountFactor := 8*(5000 + 9*128)

set_option exponentiation.threshold 6000 in
set_option maxRecDepth 20000 in
private theorem block_factor_bits : blockFactor ≤ 2^5000 := by decide

theorem mid_shrinks (n : ℕ) :
    (blockCut n:ℝ)*(7/8:ℝ)^(midCount (L n)) ≤ 1 := by
  let l := L n
  have lm : l ≤ (2+l)^3 := (Nat.le_add_left ..).trans (Nat.le_pow (by decide))
  have ll : l ≤ 2^(finishCount l) := lm.trans (Nat.le_pow_clog (by decide) _)
  have big : blockCut n ≤ 2^(5000+9*finishCount l) := by
    rw [pow_add,Nat.mul_comm 9,pow_mul]
    exact Nat.mul_le_mul block_factor_bits (Nat.pow_le_pow_left ll _)
  have left := mul_le_mul_of_nonneg_left (rate_power (5000+9*finishCount l)) (by positivity : 0≤(blockCut n:ℝ))
  apply left.trans
  rw [mul_one_div,div_le_one (by positivity)]
  exact_mod_cast big

theorem mid_count {l : ℕ} (hl : 1 ≤ l) :
    (midCount l:ℝ)*(l:ℝ)^(6/7:ℝ) ≤ midCountFactor*(l:ℝ) := by
  have logTwo : (1:ℝ)+63/log 2 ≤ 128 := by
    have hz := log_two_gt_d9
    have h : 63/log 2 ≤ 127 := (div_le_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith)
    linarith
  have ll : (1:ℝ) ≤ l := by exact_mod_cast hl
  have lp : (l:ℝ)^(6/7:ℝ) ≤ l :=
    (Real.rpow_le_rpow_of_exponent_le ll (by norm_num : (6/7:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have t := (Phases.finish_total_factor (s := 6/7) hl le_rfl).trans (mul_le_mul_of_nonneg_right logTwo (by positivity))
  have c := mul_le_mul_of_nonneg_left lp (by positivity : (0:ℝ) ≤ 5000)
  dsimp only [midCount,midCountFactor]; push_cast
  linarith only [c,t]

def midErrorFactor := 512*stageErrorConstant*blockFactor*midCountFactor
def midPick (F : Finset (Edge G)) := runCall (validated F (middleCandidate F) (middleBudget n)
  (middleAllowance n (F.card ⌈/⌉ n)))

theorem middle_phase (h : Hidden G) (F : Finset (Edge G)) (p : Prediction G)
    (hn : 2 ≤ n) (largeL : 2^32 ≤ L n) (afford : blockCut n*L n ≤ n)
    (sub : p.pending ⊆ F) (size : p.pending.card ≤ n*blockCut n) :
    let l := L n
    let alg := roundsPlan midPick (l^2) (midCount l) p
    RetryPlan.Valid h (rare n) (fun z => z.pending ⊆ p.pending ∧ z.pending.card ≤ n*l^2 ∧
      mistakes h F z ≤ mistakes h F p + midErrorFactor*n*l) (midCount l) alg := by
  let l := L n
  let E := middleAllowance n (blockCut n)
  have hl := two_le_L hn
  have lp : 1 ≤ l := by dsimp [l]; omega
  have hn' : 0 < n := by omega
  have upper (U : Finset (Edge G)) (su : U ⊆ p.pending) : U.card ⌈/⌉ n ≤ blockCut n :=
    (ceilDiv_le_iff_le_mul hn').mpr ((card_le_card su).trans size)
  have good (U : Finset (Edge G)) (su : U ⊆ p.pending) (big : n*l^2 < U.card) :
      RetryPlan.Valid h (rare n) (accepted h U E) 1 (midPick U) := by
    let D := U.card ⌈/⌉ n
    have high : l^2 ≤ D := (Nat.lt_of_not_ge (fun le => big.not_ge ((ceilDiv_le_iff_le_mul hn').mp le))).le
    have active : 2^32*l ≤ D := (Nat.mul_le_mul_right l largeL).trans ((sq l).symm.le.trans high)
    have test := (Nat.mul_le_mul_right l (upper U su)).trans afford
    apply RetryPlan.valid_mono (middle_call h U hn active high test)
    rintro z ⟨zs,zv,ze⟩
    refine ⟨zs,zv,ze.trans (Nat.mul_le_mul_left _ ?_)⟩
    unfold denominator
    exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.log_mono_right (upper U su))))
  have run := rounds_valid h F p sub midPick (l^2) (midCount l) E good
  have contraction : (p.pending.card:ℝ)*(7/8:ℝ)^(midCount l) ≤ n := calc
    _ ≤ ((n:ℝ)*blockCut n)*(7/8:ℝ)^(midCount l) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
    _ = (n:ℝ)*((blockCut n:ℝ)*(7/8:ℝ)^(midCount l)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (mid_shrinks n)
  have rate : (denominator (blockCut n) 8:ℝ) ≤ blockFactor*(l:ℝ)^(6/7:ℝ) := by
    have bp : 1 ≤ blockFactor := by decide
    have dpos : 0 < blockCut n := Nat.mul_pos bp (pow_pos lp 9)
    apply (denominator_bounds dpos (by decide : 8 ≤ 98)).1.trans
    change ((blockFactor*l^9:ℕ):ℝ)^(8/98:ℝ) ≤ _
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by positivity)]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast bp) (by norm_num : (8/98:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    · apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast lp); norm_num
  have errors : midCount l*E ≤ midErrorFactor*n*l := by
    have u := mul_le_mul_of_nonneg_left rate (by positivity : 0 ≤ (midCount l:ℝ))
    have v := mul_le_mul_of_nonneg_left (mid_count lp) (by positivity : (0:ℝ) ≤ blockFactor)
    have bound : (midCount l:ℝ)*denominator (blockCut n) 8 ≤ blockFactor*(midCountFactor:ℝ)*l := by
      nlinarith only [u,v]
    have done := mul_le_mul_of_nonneg_left bound (by positivity : (0:ℝ) ≤ 512*stageErrorConstant*n)
    exact_mod_cast (show (midCount l:ℝ)*E ≤ midErrorFactor*n*l by
      dsimp only [E,middleAllowance,midErrorFactor]; push_cast; nlinarith only [done])
  apply RetryPlan.valid_mono run
  rintro z ⟨zs,zv,ze⟩
  refine ⟨zs,?_,ze.trans (Nat.add_le_add_left errors _)⟩
  have big : (n:ℝ) ≤ n*((l^2:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n (pow_pos lp 2)
  have bnd := zv.trans (max_le le_rfl (contraction.trans big))
  exact_mod_cast bnd

end OptimalSorting.HighProbability
