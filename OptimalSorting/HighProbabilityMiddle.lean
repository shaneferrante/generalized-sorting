import OptimalSorting.HighProbabilityLowPredictor

namespace OptimalSorting.HighProbability
open Model FiniteProgram Incidences Incidences.Array Partial PairParameters Phases Finset Real
variable {n : ℕ} {G : Graph n}

def middleRate (D j : ℕ) := if j < 3 then stageRate D j else denominator D 7
def middleCost := 6*stageQueryConstant+fixedQueries+(8+maskQueries)*inputErrorConstant
def middleCandidate (F : Finset (Edge G)) := ratePredictor F (middleRate (F.card ⌈/⌉ n)) 4
def middleAllowance (n D : ℕ) := 512*stageErrorConstant*n*denominator D 8
def middleBudget (n : ℕ) := 64*(128*coarseDenominator^2+middleCost)*n

private theorem extra_rate {D : ℕ} (hd : 0<D) : 0 < denominator D 7 ∧ denominator D 7 ≤ D :=
  ⟨Nat.two_pow_pos _,(Nat.pow_le_pow_right (by decide : 0 < 2) (show 7*Nat.log 2 D/98 ≤ Nat.log 2 D by omega)).trans (Nat.pow_log_le_self _ hd.ne')⟩

private theorem three_stages (a : Incidences.Array G) (hw : 0 < a.width) (hn : 0 < n) :
    runStages a.allSlots (rateStages a hw hn (middleRate a.width)) 3 =
      runStages a.allSlots (ordinaryStages a hw hn) 3 := by
  rfl

theorem middle_pairs (a : Incidences.Array G) (h : Hidden G) (ha : Active a)
    (high : (L n)^2 ≤ a.width) :
    let D := a.width
    let step := rateStages a ha.width_pos (by have := ha.size; omega) (middleRate D)
    let p := runStages a.allSlots step 4
    cost h p ≤ middleCost*(n:ℝ) ∧
      mean h p (errors (initialBad a h)) ≤ 4*stageErrorConstant*(n:ℝ)*denominator D 8 := by
  let D := a.width
  let l := L n
  let rate := middleRate D
  let step := rateStages a ha.width_pos (by have := ha.size; omega) rate
  let W := initialBad a h
  let p := runStages a.allSlots step 3
  let u := denominator D 7
  have nr : (1:ℝ)≤n := by exact_mod_cast (show 1≤n from (by decide : 1≤2).trans ha.size)
  have dr : (1:ℝ)≤D := by exact_mod_cast ha.width_pos
  have dp : (0:ℝ)<D := by linarith
  have ⟨up,ud⟩ := extra_rate ha.width_pos
  have runEq : p = runStages a.allSlots (ordinaryStages a ha.width_pos (by have := ha.size; omega)) 3 := three_stages ..
  have he := stages_errors a h ha 2
  have e3 : mean h p (errors W) ≤ stageErrorConstant*(n:ℝ)*(D:ℝ)^(1/7:ℝ) := by
    rw [runEq]
    convert he using 1; norm_num [rateExponent,D]
  have fourth := denominator_bounds ha.width_pos (by decide : 7 ≤ 98)
  have relation : (D:ℝ)^(1/7:ℝ) ≤ 16*(u:ℝ)^2 := calc
    _ = ((D:ℝ)^(7/98:ℝ))^2 := by rw [← Real.rpow_mul_natCast dp.le]; norm_num
    _ ≤ (4*(u:ℝ))^2 := pow_le_pow_left₀ (by positivity) fourth.2 2
    _ = _ := by ring
  have ex : mean h p (errors W) ≤ inputErrorConstant*(n:ℝ)*(u:ℝ)^2 := by
    apply e3.trans
    have z := mul_le_mul_of_nonneg_left relation (by positivity : 0 ≤ (stageErrorConstant:ℝ)*n)
    unfold inputErrorConstant; push_cast; linarith only [z]
  have r3 : rate 3 = u := rfl
  have hroot : (l:ℝ) ≤ sqrt D := (Real.le_sqrt (by positivity) dp.le).mpr (by exact_mod_cast high)
  have uroot : (u:ℝ) ≤ sqrt D := fourth.1.trans (by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le dr (by norm_num))
  have product : (l:ℝ)*u ≤ D := (mul_le_mul hroot uroot (by positivity) (by positivity)).trans_eq (Real.mul_self_sqrt dp.le)
  have price := stage_price a h ha rate 3 up (ud.trans ha.width) inputErrorConstant ex (by
    change (l:ℝ)*mean h p (errors W) ≤ inputErrorConstant*n*u*D
    apply (mul_le_mul_of_nonneg_left ex (by positivity)).trans
    nlinarith only [mul_le_mul_of_nonneg_left product (by positivity : 0 ≤ (inputErrorConstant:ℝ)*n*u)])
  have cheap := stages_cost a h ha 3 (by decide)
  have first : cost h p ≤ 6*stageQueryConstant*(n:ℝ) := by
    rw [runEq]
    apply cheap.trans
    have v := (div_le_one (Real.sqrt_pos.mpr dp)).mpr hroot
    nlinarith only [mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (stageQueryConstant:ℝ)*n)]
  constructor
  · apply price.trans
    unfold middleCost; push_cast
    linarith only [first]
  · let E := stageErrorConstant*(n:ℝ)*(D:ℝ)^(8/98:ℝ)
    have er (v : Option (Restricted a.allSlots)) : mean h (FiniteProgram.advance step 3 v) (errors W) ≤ E := by
      cases v with
      | none => exact (by dsimp [E]; positivity : 0 ≤ E)
      | some U =>
        let bad := U.val ∩ W
        have cnt : bad.card ≤ n*D := (card_le_card (inter_subset_left.trans U.property)).trans ((card_range _).le.trans ha.slots)
        have div : (bad.card:ℝ)/((u:ℝ)*n) ≤ D := (div_le_iff₀ (by positivity)).mpr (by
          have cc : (bad.card:ℝ) ≤ n*D := by exact_mod_cast cnt
          have ur : (1:ℝ)≤u := by exact_mod_cast up
          nlinarith only [cc,mul_le_mul_of_nonneg_left ur (by positivity : 0 ≤ (n:ℝ)*D)])
        have bound := log_two_add_le dr (by norm_num : 0 < (1/98:ℝ)) (by norm_num)
        norm_num at bound
        have lg := (log_le_log (by positivity : 0 < 2+(bad.card:ℝ)/((u:ℝ)*n)) (add_le_add_left div 2)).trans bound
        have lp : 0 ≤ log (2+(bad.card:ℝ)/((u:ℝ)*n)) := log_nonneg (by linarith [show 0 ≤ (bad.card:ℝ)/((u:ℝ)*n) by positivity])
        have weight := mul_le_mul fourth.1 lg lp (by positivity : 0 ≤ (D:ℝ)^(7/98:ℝ))
        have join : (D:ℝ)^(7/98:ℝ)*(D:ℝ)^(1/98:ℝ) = (D:ℝ)^(8/98:ℝ) := by
          rw [← Real.rpow_add dp]; norm_num
        have hh := (rate_stage_bounds a h ha rate 3 U up (ud.trans ha.width)).mistake_mean
        rw [FiniteProgram.advance,mean_map]
        simp_rw [errors_restrict]
        apply hh.trans
        have one := one_le_mul_of_one_le_of_one_le nr (Real.one_le_rpow dr (by norm_num : 0≤(8/98:ℝ)))
        change 1+1400*ordinaryDivisor*(n:ℝ)*u*log (2+(bad.card:ℝ)/((u:ℝ)*n)) ≤ E
        dsimp only [E,stageErrorConstant]; push_cast
        have split : (D:ℝ)^(7/98:ℝ)*(294*(D:ℝ)^(1/98:ℝ)) = 294*(D:ℝ)^(8/98:ℝ) := by rw [← join]; ring
        change (u:ℝ)*log (2+(bad.card:ℝ)/((u:ℝ)*n)) ≤ (D:ℝ)^(7/98:ℝ)*(294*(D:ℝ)^(1/98:ℝ)) at weight
        rw [split] at weight
        nlinarith only [one,mul_le_mul_of_nonneg_left weight (by positivity : 0 ≤ 1400*(ordinaryDivisor:ℝ)*n)]
    change mean h (runStages a.allSlots step (3+1)) (errors W) ≤ _
    rw [runStages,mean_bind]
    apply ((eval_mono h 0 _ _ er _).trans_eq (mean_const ..)).trans
    dsimp only [E]
    have errScale := (denominator_bounds ha.width_pos (by decide : 8 ≤ 98)).2
    linarith only [mul_le_mul_of_nonneg_left errScale (by positivity : 0 ≤ (stageErrorConstant:ℝ)*n)]

theorem middle_attempt (h : Hidden G) (F : Finset (Edge G)) (hn : 2 ≤ n)
    (active : 2^32*L n ≤ F.card ⌈/⌉ n) (high : (L n)^2 ≤ F.card ⌈/⌉ n)
    (afford : (F.card ⌈/⌉ n)*L n ≤ n) :
    let D := F.card ⌈/⌉ n
    let t := middleAllowance n D
    let alg := validated F (middleCandidate F) (middleBudget n) t
    maxQueries alg ≤ middleBudget n+2240*n ∧
    mean h alg (fun o => if o.isNone then 1 else 0) ≤ 1/2 ∧
    mean h alg (fun o => o.elim 0 fun z => if t < mistakes h F z then 1 else 0) ≤ rare n := by
  let D := F.card ⌈/⌉ n
  let rate := middleRate D
  have hl := two_le_L hn
  have hd : 0 < D := by dsimp [D]; omega
  have hc := density_bounds F (by omega)
  have hR (j : ℕ) : 0 < rate j ∧ rate j ≤ n := by
    dsimp only [rate,middleRate]
    split
    · exact ⟨stageRate_pos ..,(stageRate_le hd j).trans hc.2.1⟩
    · exact ⟨(extra_rate hd).1,(extra_rate hd).2.trans hc.2.1⟩
  have g := rate_predictor_bounds h F rate 4 (by decide) hn active (fun j _ => hR j)
    (middleCost*(n:ℝ)) (4*stageErrorConstant*(n:ℝ)*denominator D 8) (by
      intro xs D' a hw hn'
      have arr : Active a := ⟨hn,hc.2.1,(edgeList_length F).le.trans hc.1,active⟩
      exact middle_pairs a h arr high)
  have positive : 1 ≤ denominator D 8 := Nat.one_le_two_pow
  have cap : n ≤ middleAllowance n D := (Nat.le_mul_of_pos_left n (by decide : 0 < 512*stageErrorConstant)).trans
    (Nat.le_mul_of_pos_right _ positive)
  have test : F.card*L n ≤ n*middleAllowance n D :=
    (Nat.mul_le_mul_right _ hc.1).trans ((Nat.mul_assoc ..).le.trans (Nat.mul_le_mul_left n (afford.trans cap)))
  have ht : 0 < middleAllowance n D := (show 0 < n by omega).trans_le cap
  have hF : 0 < F.card := by by_contra! hz; simp [D,Nat.le_zero.mp hz] at hd
  refine ⟨validated_cap _ _ _ _ ht test,?_,validated_sound _ _ _ _ _ ht⟩
  apply validated_progress _ _ _ _ _ ht hF
  · apply g.1.trans; unfold middleBudget; push_cast; linarith
  · exact g.2.1.trans (by linarith [Nat.cast_nonneg (α := ℝ) F.card])
  · exact g.2.2.trans_eq (by dsimp only [middleAllowance]; push_cast; ring)

end OptimalSorting.HighProbability
