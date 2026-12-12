import OptimalSorting.HighProbabilityPreliminary

namespace OptimalSorting.HighProbability
open Model FiniteProgram Incidences Finset Partial DenseNode Phases PairParameters DenseBlock
variable {n : ℕ} {G : Graph n}

def validated (F : Finset (Edge G)) (candidate : FiniteProgram G (Prediction G)) (budget t : ℕ) :=
  trial candidate budget (fun z => decide (8*z.pending.card ≤ 7*F.card))
    (fun z => checkNode F z.direction t z.pending)

theorem validated_cap (F : Finset (Edge G)) (candidate : FiniteProgram G (Prediction G)) (budget t : ℕ)
    (ht : 0 < t) (afford : F.card*L n ≤ n*t) :
    maxQueries (validated F candidate budget t) ≤ budget+2240*n := by
  apply (bind_max _ _ (2240*n) ?_).trans (Nat.add_le_add_right (limit_queries candidate budget) _)
  intro o
  cases o with
  | none => exact Nat.zero_le _
  | some z =>
    dsimp only
    split
    · apply (map_max _ _).trans
      apply (validate_max ..).trans
      split
      · apply validation_draw_bound ht
        rw [edgeList_length]
        exact (Nat.mul_le_mul_right _ (card_le_card sdiff_subset)).trans afford
      · exact Nat.zero_le _
    · exact Nat.zero_le _

theorem validated_sound (h : Hidden G) (F : Finset (Edge G)) (candidate : FiniteProgram G (Prediction G))
    (budget t : ℕ) (ht : 0 < t) :
    mean h (validated F candidate budget t) (fun o => o.elim 0 fun z => if t < mistakes h F z then 1 else 0) ≤ rare n := by
  apply trial_false_accept _ _ _ _ _ _ _ (by unfold rare; positivity)
  intro z _ bad
  have v := validation_probability h (entries (F \ z.pending) z.direction) t ht
  rw [entries_errors] at v
  change t < (wrong h z.direction (F \ z.pending)).card at bad
  have small : ¬2*(wrong h z.direction (F \ z.pending)).card<t := by omega
  simpa [bad,small,checkNode] using v

theorem validated_progress (h : Hidden G) (F : Finset (Edge G)) (candidate : FiniteProgram G (Prediction G))
    (budget t : ℕ) (ht : 0 < t) (hF : 0 < F.card)
    (cheap : cost h candidate ≤ ((budget:ℝ)+1)/64)
    (shrink : mean h candidate (fun z => (z.pending.card:ℝ)) ≤ 3*(F.card:ℝ)/8)
    (accurate : mean h candidate (fun z => (mistakes h F z:ℝ)) ≤ (t:ℝ)/128) :
    mean h (validated F candidate budget t) (fun o => if o.isNone then 1 else 0) ≤ 1/2 := by
  let keep (z : Prediction G) := decide (8*z.pending.card ≤ 7*F.card)
  let good (z : Prediction G) := 2*mistakes h F z < t
  have complete (z : Prediction G) (_ : keep z) (hz : good z) :
      mean h (checkNode F z.direction t z.pending) (fun b => if b then 0 else 1) ≤ rare n := by
    have hv := validation_probability h (entries (F \ z.pending) z.direction) t ht
    rw [entries_errors] at hv
    change 2*(wrong h z.direction (F \ z.pending)).card<t at hz
    have up : ¬t < (wrong h z.direction (F \ z.pending)).card := by omega
    convert hv using 2
    funext b; cases b <;> simp [hz,up]
  have hh := trial_failure h candidate budget keep _ good (rare n) (by unfold rare; positivity) complete
  apply hh.trans
  have obs (z : Prediction G) :
      (if keep z ∧ good z then (0:ℝ) else 1) ≤
        (8/(7*(F.card:ℝ)))*z.pending.card + (2/(t:ℝ))*mistakes h F z := by
    have v0 : 0 ≤ (8/(7*(F.card:ℝ)))*z.pending.card := by positivity
    have e0 : 0 ≤ (2/(t:ℝ))*mistakes h F z := by positivity
    by_cases hk : keep z
    · by_cases hg : good z
      · simp [hk,hg]; positivity
      · have too : t ≤ 2*mistakes h F z := Nat.le_of_not_gt hg
        have up := (one_le_div (by exact_mod_cast ht : 0 < (t:ℝ))).mpr (show (t:ℝ) ≤ 2*(mistakes h F z:ℝ) by exact_mod_cast too)
        simp only [hk,hg,and_false,if_false]
        linarith only [v0,up,show (2/(t:ℝ))*mistakes h F z = (2*(mistakes h F z:ℝ))/t by ring]
    · have too : 7*F.card < 8*z.pending.card := by simpa [keep] using hk
      have up := (one_le_div (by positivity : 0 < 7*(F.card:ℝ))).mpr (show 7*(F.card:ℝ) ≤ 8*(z.pending.card:ℝ) by exact_mod_cast too.le)
      rw [if_neg (fun h => hk h.1)]
      linarith only [e0,up,show (8/(7*(F.card:ℝ)))*z.pending.card = (8*(z.pending.card:ℝ))/(7*F.card) by ring]
  have m := eval_mono h 0 _ _ obs candidate
  change mean h _ _ ≤ mean h _ _ at m
  rw [mean_add,mean_scale,mean_scale] at m
  have v := mul_le_mul_of_nonneg_left shrink (by positivity : 0 ≤ 8/(7*(F.card:ℝ)))
  have e := mul_le_mul_of_nonneg_left accurate (by positivity : 0 ≤ 2/(t:ℝ))
  have ch := (div_le_iff₀ (by positivity : 0 < (budget:ℝ)+1)).mpr (cheap.trans_eq (by ring) : cost h candidate ≤ 1/64 * ((budget:ℝ)+1))
  have nt : (t:ℝ) ≠ 0 := by positivity
  have nf : (F.card:ℝ) ≠ 0 := by positivity
  have vr : 8/(7*(F.card:ℝ))*(3*(F.card:ℝ)/8) = 3/7 := by field_simp
  have er : 2/(t:ℝ)*((t:ℝ)/128) = 1/64 := by field_simp; norm_num
  have r : rare n ≤ 1/64 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have two : (2:ℝ) ≤ n+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (by norm_num : (64:ℝ) ≤ 2^28).trans (pow_le_pow_left₀ (by norm_num) two 28)
  rw [vr] at v
  rw [er] at e
  linarith only [m,v,e,ch,r]

def preliminaryBudget (n : ℕ) := 64*denseQueries*n
def preliminaryAllowance (n : ℕ) := 128*720001*n*L n

/-- From each active public edge set, a dense preliminary attempt costs a
fixed multiple of n on every execution and succeeds with probability at least
one half. The false-acceptance estimate is conditional on the actual input. -/
theorem preliminary_attempt (h : Hidden G) (F : Finset (Edge G)) (hn : 2 ≤ n)
    (active : denseThreshold*(L n)^6 ≤ F.card ⌈/⌉ n) :
    let t := preliminaryAllowance n
    let p := validated F (preliminary F) (preliminaryBudget n) t
    maxQueries p ≤ (64*denseQueries+2240)*n ∧
    mean h p (fun o => if o.isNone then 1 else 0) ≤ 1/2 ∧
    mean h p (fun o => o.elim 0 fun z => if t < mistakes h F z then 1 else 0) ≤ rare n := by
  have hl := two_le_L hn
  have ht : 0 < preliminaryAllowance n := by unfold preliminaryAllowance; positivity
  have size := edge_count F
  have afford : F.card*L n ≤ n*preliminaryAllowance n := by
    apply (Nat.mul_le_mul_right _ size).trans
    unfold preliminaryAllowance
    nlinarith only [show 0 ≤ n^2*L n by positivity]
  have hF : 0 < F.card := by
    by_contra! hz
    simp [Nat.le_zero.mp hz] at active
    have hc : 0 < denseThreshold := by decide
    have := Nat.mul_pos hc (pow_pos (show 0<L n by omega) 6); omega
  obtain ⟨cq,cv,ce⟩ := preliminary_bounds h F hn active
  refine ⟨(validated_cap F _ _ _ ht afford).trans_eq (by unfold preliminaryBudget; ring),?_,validated_sound _ _ _ _ _ ht⟩
  apply validated_progress _ _ _ _ _ ht hF
  · apply cq.trans; unfold preliminaryBudget; push_cast; linarith
  · exact cv.trans_eq (by ring)
  · exact ce.trans_eq (by unfold preliminaryAllowance; push_cast; ring)

end OptimalSorting.HighProbability
