import OptimalSorting.PartialStages

namespace OptimalSorting.Partial
open Finset Model Incidences Incidences.Array FiniteProgram PairParameters Phases Real
variable {n : ℕ} {G : Graph n} (a : Incidences.Array G)

def inputErrorConstant := 16*stageErrorConstant
def stageQueryConstant := fixedQueries + 8*inputErrorConstant + maskQueries*inputErrorConstant

theorem input_errors (h : Hidden G) (ha : Active a) (j : ℕ) (hj : j < 3) :
    let D := a.width
    let step := ordinaryStages a ha.width_pos (by have := ha.size; omega)
    mean h (runStages a.allSlots step j) (errors (initialBad a h)) ≤
      inputErrorConstant*n*(stageRate D j:ℝ)^2 := by
  let D := a.width
  let W := initialBad a h
  let step := ordinaryStages a ha.width_pos (by have := ha.size; omega)
  let u := stageRate D j
  let A := stageErrorConstant*(n:ℝ)
  let e := (rateExponent j:ℝ)/98
  have he : mean h (runStages a.allSlots step j) (errors W) ≤ A*(D:ℝ)^(e*2) := by
    have hb : W ⊆ a.allSlots := a.eligible_subset h _ _ _ _ _ _
    have hc := (card_le_card hb).trans ((card_range _).le.trans ha.slots)
    have hd : (W.card:ℝ) ≤ n*D := by exact_mod_cast hc
    have ha' : (1:ℝ) ≤ stageErrorConstant := by exact_mod_cast (show 1 ≤ stageErrorConstant by decide)
    dsimp only [e]
    interval_cases j
    · change ((W ∩ a.allSlots).card:ℝ) ≤ A*(D:ℝ)^((((49:ℝ)/98)*2))
      rw [inter_eq_left.mpr hb]; norm_num
      exact hd.trans (by dsimp [A]; nlinarith only [mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ (n:ℝ)*D)])
    · have hh := stages_errors a h ha 0
      convert hh using 1; norm_num [A,D,rateExponent]
    · have hh := stages_errors a h ha 1
      convert hh using 1; norm_num [A,D,rateExponent]
  have hu := (denominator_bounds ha.width_pos ((rate_small j).trans (by decide : 49 ≤ 98))).2
  change (D:ℝ)^e ≤ 4*u at hu
  have hpow : (D:ℝ)^(e*2) ≤ 16*(u:ℝ)^2 := by
    rw [Real.rpow_mul (by positivity)]
    simpa only [Real.rpow_two,show (4*(u:ℝ))^2 = 16*(u:ℝ)^2 by ring] using
      pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hu 2
  apply he.trans
  exact (mul_le_mul_of_nonneg_left hpow (by dsimp [A]; positivity)).trans_eq (by dsimp [A,inputErrorConstant]; push_cast; ring)

theorem stages_cost (h : Hidden G) (ha : Active a) (j : ℕ) (hj : j ≤ 3) :
    let D := a.width
    let step := ordinaryStages a ha.width_pos (by have := ha.size; omega)
    cost h (runStages a.allSlots step j) ≤ j*(stageQueryConstant*(n:ℝ)*(1+L n/sqrt D)) := by
  let D := a.width
  let W := initialBad a h
  let step := ordinaryStages a ha.width_pos (by have := ha.size; omega)
  let price := stageQueryConstant*(n:ℝ)*(1+L n/sqrt D)
  change cost h (runStages a.allSlots step j) ≤ j*price
  induction j with
  | zero => simp [runStages,cost,eval]
  | succ j ih =>
    let u := stageRate D j
    have hu : (0:ℝ) < u := by exact_mod_cast stageRate_pos D j
    have hd : (0:ℝ) < D := by exact_mod_cast ha.width_pos
    have hd1 : (1:ℝ) ≤ D := by exact_mod_cast ha.width_pos
    have hsqrt : (u:ℝ) ≤ sqrt D := calc
      _ ≤ (D:ℝ)^((rateExponent j:ℝ)/98) := (denominator_bounds ha.width_pos ((rate_small j).trans (by decide : 49 ≤ 98))).1
      _ ≤ _ := by
        rw [Real.sqrt_eq_rpow]
        apply Real.rpow_le_rpow_of_exponent_le hd1
        linarith [show (rateExponent j:ℝ) ≤ 49 by exact_mod_cast rate_small j]
    let c := 8/(u:ℝ)^2 + (maskQueries:ℝ)*L n/((u:ℝ)*D)
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hstep := prefix_queries h a.allSlots W step j (fixedQueries*(n:ℝ)) c (by positivity) (by
      intro U
      have hh := (stage_bounds a h ha j U).query_mean
      change cost h (step j U) ≤ _ at hh
      apply hh.trans_eq
      dsimp only [c]; rw [inter_comm W U.val]; ring)
    have hm := input_errors a h ha j (by omega)
    have hz := mul_le_mul_of_nonneg_left hm hc
    have hcan : c*(inputErrorConstant*(n:ℝ)*u^2) =
        8*inputErrorConstant*n + (maskQueries:ℝ)*inputErrorConstant*n*L n*(u/D) := by
      dsimp [c]; field_simp
    have hdiv : (u:ℝ)/D ≤ 1/sqrt D := by
      apply (div_le_div_iff₀ hd (Real.sqrt_pos.mpr hd)).mpr
      have hh := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg (D:ℝ))
      rw [Real.mul_self_sqrt hd.le] at hh; linarith
    have hbound := mul_le_mul_of_nonneg_left hdiv
      (by positivity : 0 ≤ (maskQueries:ℝ)*inputErrorConstant*n*L n)
    have hcoeff : (maskQueries:ℝ)*inputErrorConstant ≤ stageQueryConstant := by
      unfold stageQueryConstant; push_cast; linarith [Nat.cast_nonneg fixedQueries (α := ℝ),Nat.cast_nonneg inputErrorConstant (α := ℝ)]
    have hcoef2 := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ (n:ℝ)*L n /sqrt D)
    change c*mean h (runStages a.allSlots step j) (errors W) ≤ c*(inputErrorConstant*(n:ℝ)*u^2) at hz
    rw [hcan] at hz
    have hcost : fixedQueries*(n:ℝ) + c*mean h (runStages a.allSlots step j) (errors W) ≤ price := by
      dsimp only [price]; unfold stageQueryConstant at hcoef2 ⊢
      push_cast at hcoef2 ⊢
      simp only [div_eq_mul_inv] at hz hbound hcoef2 ⊢
      nlinarith only [hz,hbound,hcoef2,show 0 ≤ (maskQueries:ℝ)*inputErrorConstant*n by positivity]
    have hprev := ih (by omega)
    push_cast
    linarith only [hstep,hcost,hprev]

end OptimalSorting.Partial
