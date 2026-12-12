import OptimalSorting.Schedule

namespace OptimalSorting.Schedule
open Model Finset FiniteProgram Partial Preparation Phases Dense DenseBlock Real
variable {n : ℕ} {G : Graph n}

def densePhase (F : Finset (Edge G)) := rounds densePredictor (denseThreshold*(L n)^6) F (denseCount (L n))
def finishPhase (F : Finset (Edge G)) := rounds (fun U => predictor U coarseDenominator)
  (2^32*L n) F (finishCount (L n))

def sizeFactor := 1+2*denseThreshold

theorem dense_phase_bounds (h : Hidden G) (F : Finset (Edge G)) (hn : 2 ≤ n) :
    let p := densePhase F
    mean h p (fun z => (z.pending.card:ℝ)) ≤ sizeFactor*n*(L n:ℝ)^6 ∧
    cost h p ≤ 3*denseQueries*n*L n ∧
    mean h p (fun z => (mistakes h F z:ℝ)) ≤ 3*leafConstant*n*L n := by
  let r := height (L n)
  let b := B r
  let q := Q r
  let cut := denseThreshold*(L n)^6
  let k := denseCount (L n)
  have hL := two_le_L hn
  have hq : 2 ≤ q := Nat.le_pow (Nat.two_pow_pos _)
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hspec : Contract h densePredictor cut F q (denseQueries*(n:ℝ)*b) (leafConstant*(n:ℝ)*b) := by
    refine ⟨by linarith,by positivity,by positivity,?_⟩
    intro U _ active
    obtain ⟨hs,he,hc⟩ := dense_predictor h U hn active
    exact ⟨hs,hc,he⟩
  obtain ⟨hs,hc,he⟩ := round_bounds h (by omega) _ _ _ _ _ _ hspec k
  have hpow : F.card ≤ q^k := (edge_count F).trans (dense_power n)
  have hfirst := (div_le_one (by positivity : 0 < (q:ℝ)^k)).mpr (show (F.card:ℝ) ≤ (q:ℝ)^k by exact_mod_cast hpow)
  have htail : (q:ℝ)*(n*cut)/(q-1) ≤ 2*(n*cut) := (div_le_iff₀ (by linarith)).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right hq' (by positivity : 0 ≤ (n:ℝ)*cut)])
  have hone : (1:ℝ) ≤ n*(L n:ℝ)^6 := by exact_mod_cast Nat.mul_pos (show 0<n by omega) (pow_pos (show 0<L n by omega) 6)
  have hbL : b ≤ L n := (Nat.lt_two_pow_self.le : b ≤ 2^b).trans (root_scale hL).1
  have hb : b*k ≤ 3*L n := by have := (dense_schedule (L n)).2; change b*k ≤ 2*L n+b at this; omega
  have hb' : (b:ℝ)*k ≤ 3*L n := by exact_mod_cast hb
  constructor
  · apply hs.trans
    have hh := add_le_add hfirst htail
    dsimp only [cut,sizeFactor] at hh ⊢; push_cast at hh ⊢
    linarith only [hh,hone]
  constructor
  · apply hc.trans
    calc
      _ = (denseQueries*(n:ℝ))*(b*k) := by ring
      _ ≤ (denseQueries*(n:ℝ))*(3*L n) := mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = _ := by ring
  · apply he.trans
    calc
      _ = (leafConstant*(n:ℝ))*(b*k) := by ring
      _ ≤ (leafConstant*(n:ℝ))*(3*L n) := mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = _ := by ring

/-- The error estimate here conditions on the pending set received from the dense phase. -/
theorem finish_phase_bounds (h : Hidden G) (F : Finset (Edge G)) (hn : 2 ≤ n) :
    let p := finishPhase F
    let k := finishCount (L n)
    let d := F.card ⌈/⌉ n
    mean h p (fun z => (z.pending.card:ℝ)) ≤ F.card/(4:ℝ)^k + 4*(n:ℝ)*(2^32*L n)/3 ∧
    cost h p ≤ (2*queryConstant*(n:ℝ))*((1+63/log 2)*L n) ∧
    mean h p (fun z => (mistakes h F z:ℝ)) ≤ k*(stageErrorConstant*n*(d:ℝ)^(1/7:ℝ)) := by
  let cut := 2^32*L n
  let d := F.card ⌈/⌉ n
  let k := finishCount (L n)
  have hL := two_le_L hn
  have hL' : (1:ℝ) ≤ L n := by exact_mod_cast (show 1 ≤ L n by omega)
  have hsqrt : 1 ≤ sqrt (L n) := (Real.one_le_sqrt).mpr hL'
  have hspec : Contract h (fun U => predictor U coarseDenominator) cut F 4 (2*queryConstant*n*sqrt (L n))
      (stageErrorConstant*n*(d:ℝ)^(1/7:ℝ)) := by
    refine ⟨by norm_num,by positivity,by positivity,?_⟩
    intro U hU active
    obtain ⟨hs,he,hc⟩ := partial_predictor h U hn active
    have hmin : L n ≤ U.card ⌈/⌉ n := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^32)).trans active
    have hden := Real.sqrt_le_sqrt (show (L n:ℝ) ≤ (U.card ⌈/⌉ n:ℕ) by exact_mod_cast hmin)
    have hpos : 0 < sqrt (U.card ⌈/⌉ n:ℕ) := by linarith
    have hh : (L n:ℝ)/sqrt (U.card ⌈/⌉ n:ℕ) ≤ sqrt (L n) := (div_le_iff₀ hpos).mpr
      ((Real.mul_self_sqrt (by positivity : 0 ≤ (L n:ℝ))).symm.le.trans (mul_le_mul_of_nonneg_left hden (by positivity)))
    have hd : U.card ⌈/⌉ n ≤ d := (ceilDiv_le_iff_le_mul (show 0 < n by omega)).mpr
      ((card_le_card hU).trans (density_bounds F (by omega)).1)
    refine ⟨hs,hc.trans ?_,he.trans ?_⟩
    · have hm := mul_le_mul_of_nonneg_left (add_le_add hsqrt hh) (by positivity : 0 ≤ (queryConstant:ℝ)*n)
      linarith only [hm]
    · gcongr
  obtain ⟨hs,hc,he⟩ := round_bounds h (by omega) _ _ _ _ _ _ hspec k
  refine ⟨hs.trans_eq (by dsimp only [cut]; push_cast; ring),hc.trans ?_,he⟩
  have hfactor := finish_total_factor (show 1 ≤ L n by omega) (by norm_num : (1/2:ℝ) ≤ 6/7)
  rw [← Real.sqrt_eq_rpow] at hfactor
  exact (show (k:ℝ)*(2*queryConstant*n*sqrt (L n)) = (2*queryConstant*n)*(k*sqrt (L n)) by ring).le.trans
    (mul_le_mul_of_nonneg_left hfactor (by positivity))

end OptimalSorting.Schedule
