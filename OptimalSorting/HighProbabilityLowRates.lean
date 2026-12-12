import OptimalSorting.HighProbabilityValidated

/-! Integer witness denominators for the last low-density phases, where
L ≤ D ≤ L². Write s for the largest power of two whose eighth power
is at most D/L. The two denominators are L and ceil(L/s²). -/
namespace OptimalSorting.HighProbability
open Model FiniteProgram Incidences Incidences.Array Partial PairParameters Phases Finset Real
variable {n : ℕ} {G : Graph n}

def lowScale (D l : ℕ) := 2^(Nat.log 2 (D/l)/8)
def lastRate (D l : ℕ) := l ⌈/⌉ (lowScale D l)^2
def lowErrorFactor := 1+268*1400*ordinaryDivisor
def lowCostFactor := 2*fixedQueries+(8+maskQueries)*(1+lowErrorFactor)

theorem low_range {D l : ℕ} (hl : 0 < l) (hd : l ≤ D) (hmax : D ≤ l^2) :
    let s := lowScale D l
    let u := lastRate D l
    1 ≤ s ∧ l*s^8 ≤ D ∧ D ≤ 256*l*s^8 ∧ s^8 ≤ l ∧
    1 ≤ u ∧ u ≤ l ∧ l ≤ u*s^2 ∧ u*s^2 ≤ 2*l := by
  let z := D/l
  let s := lowScale D l
  let u := lastRate D l
  have hz : 0 < z := Nat.div_pos hd hl
  have spos : 0 < s := Nat.two_pow_pos _
  have dlow : s^8 ≤ z := by
    change (2^(Nat.log 2 z/8))^8 ≤ z
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)).trans (Nat.pow_log_le_self _ hz.ne')
  have dhigh : z < 256*s^8 := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) z
    change z < 256*(2^(Nat.log 2 z/8))^8
    rw [← pow_mul,show 256=2^8 by decide,← pow_add]
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have minD := (Nat.le_div_iff_mul_le hl).mp dlow
  have maxD : D < (256*s^8)*l := (Nat.div_lt_iff_lt_mul hl).mp dhigh
  have eighth : s^8 ≤ l := Nat.le_of_mul_le_mul_right (minD.trans (hmax.trans_eq (sq l))) hl
  have spos2 : 0 < s^2 := by positivity
  have s2 : s^2 ≤ l := (Nat.pow_le_pow_right spos (by decide : 2 ≤ 8)).trans eighth
  have cover := (ceilDiv_le_iff_le_mul spos2).mp (le_refl u)
  have safe : u ≤ l := (ceilDiv_le_iff_le_mul spos2).mpr (Nat.le_mul_of_pos_left _ spos2)
  have up : u*s^2 ≤ l+s^2 := by
    change (l ⌈/⌉ s^2)*s^2 ≤ _
    rw [Nat.ceilDiv_eq_add_pred_div]
    exact (Nat.div_mul_le_self ..).trans (Nat.sub_le ..)
  exact ⟨spos,(Nat.mul_comm ..).le.trans minD,maxD.le.trans_eq (by ring),eighth,
    by by_contra! hh; rw [show u=0 by omega,Nat.mul_zero] at cover; omega,
    safe,(cover.trans_eq (Nat.mul_comm ..)),(show u*s^2 ≤ 2*l by omega)⟩

/-- The log is only linear in the dyadic scale even at the second pair.
Using the original width here makes this bound hold at every realized input. -/
theorem low_log {s y : ℝ} (hs : 1 ≤ s) (hy : 0 ≤ y) (bound : y ≤ 256*s^10) :
    log (2+y) ≤ 268*s := by
  have spos : 0 < s := by linarith
  have pw : 1 ≤ s^10 := one_le_pow₀ hs
  have arg : 2+y ≤ 258*s^10 := by linarith
  have hh := Real.log_le_log (by positivity) arg
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
  norm_num at hh
  linarith only [hh,Real.log_le_sub_one_of_pos spos,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<258),hs]

def rateStages (a : Incidences.Array G) (hw : 0 < a.width) (hn : 0 < n) (rate : ℕ → ℕ) :
    Stage G a.allSlots := fun j U =>
  let t := a.width/ordinaryDivisor
  let P := padding n a.width
  let hp : P.Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
  a.ordinaryCall U.val P U.property hp t ((2*n) ⌈/⌉ (t+1)) (maskDraws n a.width t)
    (trials n (rate j)) flagDraws hw

theorem rate_stage_bounds (a : Incidences.Array G) (h : Hidden G) (ha : Active a)
    (rate : ℕ → ℕ) (j : ℕ) (U : Restricted a.allSlots) (hu : 0 < rate j) (hun : rate j ≤ n) :
    let W := U.val ∩ initialBad a h
    let u := rate j
    let D := a.width
    let step := rateStages a ha.width_pos (by have := ha.size; omega) rate
    CallBounds h (step j U) U.val W
      (fixedQueries*n+8*(W.card/(u:ℝ)^2)+maskQueries*L n*(W.card/((u:ℝ)*D)))
      (512*ordinaryDivisor*(W.card:ℝ)+U.val.card*(1/(2:ℝ)^64)+8*n*ordinaryDivisor+8*n*(D/ordinaryDivisor:ℕ)+1)
      (1+1400*ordinaryDivisor*(n:ℝ)*u*log (2+W.card/((u:ℝ)*n))) (4*n*rare n) := by
  have hh := ordinary_local a h U.val U.property _ hu hun ha.width ha.slots ha.flag_range.1 ha.flag_range.2 ha.size
  dsimp only at hh
  rw [a.allBad_restrict h a.allSlots U.val (Subset.refl _) U.property false false (2*(a.width/ordinaryDivisor))] at hh
  exact hh

def lowRate (D l : ℕ) (j : ℕ) := if j=0 then l else lastRate D l

/-- With either public denominator, one pair has at most K n u s expected
bulk mistakes, uniformly over the actual incoming subset. -/
theorem low_pair_mistakes (a : Incidences.Array G) (h : Hidden G) (ha : Active a)
    (hd : L n ≤ a.width) (hmax : a.width ≤ (L n)^2) (j : ℕ) :
    let s := lowScale a.width (L n)
    let rate := lowRate a.width (L n)
    let step := rateStages a ha.width_pos (by have := ha.size; omega) rate
    mean h (runStages a.allSlots step (j+1)) (errors (initialBad a h)) ≤
      lowErrorFactor*(n:ℝ)*rate j*s := by
  let l := L n
  let d := a.width
  let s := lowScale d l
  let rate := lowRate d l
  let step := rateStages a ha.width_pos (by have := ha.size; omega) rate
  let W := initialBad a h
  have hl := two_le_L ha.size
  obtain ⟨sp,_,maxD,s8,up,ul,lc,_⟩ := low_range (by omega : 0 < L n) hd hmax
  have props : 1 ≤ rate j ∧ rate j ≤ l ∧ l ≤ rate j*s^2 := by
    dsimp only [rate,lowRate]
    split
    · exact ⟨by dsimp [l]; omega,le_rfl,Nat.le_mul_of_pos_right _ (pow_pos sp 2)⟩
    · exact ⟨up,ul,lc⟩
  have ur : 1 ≤ rate j := props.1
  have hp : 0 < (rate j:ℝ) := by exact_mod_cast ur
  have nr : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n from (by decide : 1≤2).trans ha.size)
  have npos : 0 < (n:ℝ) := by linarith
  have Lcover : d ≤ 256*rate j*s^10 := calc
    _ ≤ 256*l*s^8 := maxD
    _ ≤ 256*(rate j*s^2)*s^8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ props.2.2)
    _ = _ := by ring
  have sR : (1:ℝ) ≤ s := by exact_mod_cast sp
  let E := lowErrorFactor*(n:ℝ)*rate j*s
  have hz : 0 ≤ E := by dsimp [E]; positivity
  have bounds (v : Option (Restricted a.allSlots)) : mean h (FiniteProgram.advance step j v) (errors W) ≤ E := by
    cases v with
    | none => exact hz
    | some U =>
      let bad := U.val ∩ W
      have count : bad.card ≤ n*d := (card_le_card (inter_subset_left.trans U.property)).trans ((card_range _).le.trans ha.slots)
      have div : (bad.card:ℝ)/((rate j:ℝ)*n) ≤ 256*(s:ℝ)^10 := by
        apply (div_le_iff₀ (by positivity)).mpr
        exact_mod_cast count.trans ((Nat.mul_le_mul_left _ Lcover).trans_eq (by ring) : n*d ≤ 256*s^10*(rate j*n))
      have lg := low_log sR (by positivity : 0 ≤ (bad.card:ℝ)/((rate j:ℝ)*n)) div
      have hh := (rate_stage_bounds a h ha rate j U ur (props.2.1.trans (hd.trans ha.width))).mistake_mean
      rw [FiniteProgram.advance,mean_map]
      simp_rw [errors_restrict]
      apply hh.trans
      have unit := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le nr (by exact_mod_cast ur : (1:ℝ) ≤ rate j)) sR
      dsimp only [E,lowErrorFactor]; push_cast
      change _ ≤ _ at lg
      change 1+1400*ordinaryDivisor*(n:ℝ)*rate j*log (2+(bad.card:ℝ)/((rate j:ℝ)*n)) ≤ _
      nlinarith only [unit,mul_le_mul_of_nonneg_left lg (by positivity : 0 ≤ 1400*(ordinaryDivisor:ℝ)*n*rate j)]
  change mean h (runStages a.allSlots step (j+1)) (errors W) ≤ E
  rw [runStages,mean_bind]
  exact (eval_mono h 0 _ _ bounds _).trans_eq (mean_const ..)

end OptimalSorting.HighProbability
