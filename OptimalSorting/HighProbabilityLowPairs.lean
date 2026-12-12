import OptimalSorting.HighProbabilityLowRates

namespace OptimalSorting.HighProbability
open Model FiniteProgram Incidences Incidences.Array Partial PairParameters Phases Finset Real
variable {n : ℕ} {G : Graph n}

theorem stage_price (a : Incidences.Array G) (h : Hidden G) (ha : Active a)
    (rate : ℕ → ℕ) (j : ℕ) (hu : 0 < rate j) (hun : rate j ≤ n) (C : ℕ)
    (hcross : let step := rateStages a ha.width_pos (by have := ha.size; omega) rate
      mean h (runStages a.allSlots step j) (errors (initialBad a h)) ≤ C*n*(rate j:ℝ)^2)
    (hmask : let step := rateStages a ha.width_pos (by have := ha.size; omega) rate
      (L n:ℝ)*mean h (runStages a.allSlots step j) (errors (initialBad a h)) ≤ C*n*rate j*a.width) :
    let step := rateStages a ha.width_pos (by have := ha.size; omega) rate
    cost h (runStages a.allSlots step (j+1)) ≤ cost h (runStages a.allSlots step j) +
      (fixedQueries+8*C+maskQueries*C:ℕ)*n := by
  let step := rateStages a ha.width_pos (by have := ha.size; omega) rate
  let W := initialBad a h
  let mu := mean h (runStages a.allSlots step j) (errors W)
  let u := rate j
  let d := a.width
  have up : 0 < (u:ℝ) := by exact_mod_cast hu
  have dp : 0 < (d:ℝ) := by exact_mod_cast ha.width_pos
  let slope : ℝ := 8/(u:ℝ)^2+maskQueries*L n/(u*d)
  have prev := prefix_queries h a.allSlots W step j (fixedQueries*(n:ℝ)) slope (by positivity) (by
    intro U
    have g := (rate_stage_bounds a h ha rate j U hu hun).query_mean
    apply g.trans_eq
    change fixedQueries*n+8*((U.val ∩ W).card/(u:ℝ)^2)+maskQueries*L n*((U.val ∩ W).card/((u:ℝ)*d)) = _
    rw [inter_comm W U.val]; dsimp only [slope]; ring)
  have cross : mu/(u:ℝ)^2 ≤ C*n := (div_le_iff₀ (by positivity)).mpr hcross
  have mask : (L n:ℝ)*mu/((u:ℝ)*d) ≤ C*n := (div_le_iff₀ (by positivity)).mpr (hmask.trans_eq (by ring))
  have val : slope*mu = 8*(mu/u^2)+maskQueries*((L n:ℝ)*mu/(u*d)) := by dsimp only [slope]; ring
  change _ ≤ _+_+slope*mu at prev
  rw [val] at prev
  dsimp only; push_cast
  linarith only [prev,mul_le_mul_of_nonneg_left cross (by norm_num : (0:ℝ) ≤ 8),
    mul_le_mul_of_nonneg_left mask (by positivity : (0:ℝ) ≤ maskQueries)]

/-- Both actually executed low-density pairs together have linear expected cost.
Their final mean mistake count gains a factor s as the entry density grows. -/
theorem low_pairs (a : Incidences.Array G) (h : Hidden G) (ha : Active a)
    (hd : L n ≤ a.width) (hmax : a.width ≤ (L n)^2) :
    let s := lowScale a.width (L n)
    let rate := lowRate a.width (L n)
    let step := rateStages a ha.width_pos (by have := ha.size; omega) rate
    let p := runStages a.allSlots step 2
    cost h p ≤ lowCostFactor*(n:ℝ) ∧
      (s:ℝ)*mean h p (errors (initialBad a h)) ≤ 2*lowErrorFactor*(n:ℝ)*L n := by
  let l := L n
  let D := a.width
  let s := lowScale D l
  let u := lastRate D l
  let K := lowErrorFactor
  let W := initialBad a h
  let rate := lowRate D l
  let step := rateStages a ha.width_pos (by have := ha.size; omega) rate
  have hl := two_le_L ha.size
  obtain ⟨sp,dl,_,s8,up,ul,lc,uc⟩ := low_range (by omega : 0 < L n) hd hmax
  change 1 ≤ s at sp
  change l*s^8 ≤ D at dl
  change s^8 ≤ l at s8
  change l ≤ u*s^2 at lc
  change u*s^2 ≤ 2*l at uc
  have r0 : rate 0 = l := rfl
  have r1 : rate 1 = u := rfl
  have W0 : W ⊆ a.allSlots := a.eligible_subset h _ _ _ _ _ _
  have initial : mean h (runStages a.allSlots step 0) (errors W) ≤ (n:ℝ)*D := by
    change ((W ∩ a.allSlots).card:ℝ) ≤ (n:ℝ)*D
    rw [inter_eq_left.mpr W0]
    exact_mod_cast (card_le_card W0).trans ((card_range _).le.trans ha.slots)
  have first := stage_price a h ha rate 0 (show 0 < l by dsimp [l]; omega)
    (hd.trans ha.width) 1 (by
      rw [r0]; apply initial.trans; simpa using (show (n:ℝ)*D ≤ n*(l:ℝ)^2 by exact_mod_cast Nat.mul_le_mul_left n hmax)) (by
      rw [r0]; exact (mul_le_mul_of_nonneg_left initial (by positivity)).trans_eq (by ring))
  have mid := low_pair_mistakes a h ha hd hmax 0
  change mean h (runStages a.allSlots step 1) (errors W) ≤ K*(n:ℝ)*l*s at mid
  have s6 : s^6 ≤ u := Nat.le_of_mul_le_mul_right (show s^6*s^2 ≤ u*s^2 from
    (show s^6*s^2 = s^8 by ring).le.trans (s8.trans lc)) (pow_pos sp 2)
  have s3 : s^3 ≤ u := (Nat.pow_le_pow_right sp (by decide : 3 ≤ 6)).trans s6
  have a1 : l*s ≤ u^2 := calc
    _ ≤ (u*s^2)*s := Nat.mul_le_mul_right s lc
    _ = u*s^3 := by ring
    _ ≤ u*u := Nat.mul_le_mul_left u s3
    _ = _ := (sq _).symm
  have a2 : l*(l*s) ≤ u*D := calc
    _ ≤ l*(u*s^2*s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lc)
    _ = u*(l*s^3) := by ring
    _ ≤ u*D := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left l (Nat.pow_le_pow_right sp (by decide : 3 ≤ 8))).trans dl)
  have second := stage_price a h ha rate 1 up (ul.trans (hd.trans ha.width)) K (by
    rw [r1]
    apply mid.trans
    have v : (l:ℝ)*s ≤ (u:ℝ)^2 := by exact_mod_cast a1
    linarith only [mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (K:ℝ)*n)]) (by
    rw [r1]
    have v : (l:ℝ)*(l*s) ≤ u*D := by exact_mod_cast a2
    apply (mul_le_mul_of_nonneg_left mid (by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (K:ℝ)*n)])
  have terminal := low_pair_mistakes a h ha hd hmax 1
  change mean h (runStages a.allSlots step 2) (errors W) ≤ K*(n:ℝ)*u*s at terminal
  constructor
  · change cost h (runStages a.allSlots step 2) ≤ lowCostFactor*(n:ℝ)
    change _ ≤ (0:ℝ)+ _ at first
    dsimp only [K,lowCostFactor] at first second ⊢
    push_cast at first second ⊢
    linarith only [first,second]
  · apply (mul_le_mul_of_nonneg_left terminal (by positivity : 0 ≤ (s:ℝ))).trans
    have lu : (u:ℝ)*(s:ℝ)^2 ≤ 2*(l:ℝ) := by exact_mod_cast uc
    change _ ≤ 2*K*(n:ℝ)*l
    nlinarith only [mul_le_mul_of_nonneg_left lu (by positivity : 0 ≤ (K:ℝ)*n)]

end OptimalSorting.HighProbability
