import OptimalSorting.HighProbabilityLowPhase
import OptimalSorting.HighProbabilityFair

/-! Complete public prediction with a pathwise O(n L) query cap. All errors
here are physical edge mistakes on the given fixed hidden order. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

namespace OptimalSorting.HighProbability
open Model FiniteProgram Incidences Finset Partial PairParameters Phases
variable {n : ℕ} {G : Graph n}

def requiredFactor := 51+midCountFactor+64
def predictionErrorFactor := 9*leafFactor + midErrorFactor + 3*64*256*lowErrorFactor
def tryFactor := 4*(requiredFactor+4)
def predictionQueryFactor := tryFactor*callFactor+2^32

def largeInput (n : ℕ) :=
  2 ≤ n ∧ 2^32 ≤ L n ∧ blockCut n*L n ≤ n ∧ (L n)^3 ≤ n ∧ tryFactor ≤ n

instance (n : ℕ) : Decidable (largeInput n) := by unfold largeInput; infer_instance

def predictionPlan (F : Finset (Edge G)) : PredictPlan G (Prediction G) :=
  (densePhasePlan 0 (2*L n) (startPrediction F)).bind fun z =>
    (roundsPlan midPick ((L n)^2) (midCount (L n)) z).bind (bands (bandCount (L n)))

theorem prediction_plan_cap (F : Finset (Edge G)) :
    RetryPlan.Capped (callFactor*n) (predictionPlan F) := by
  apply RetryPlan.capped_bind _ _ _ (densePhase_capped ..) (fun z => ?_)
  exact RetryPlan.capped_bind _ _ _ (rounds_capped _ _ _ _ (fun _ => call_capped _)) (bands_capped _)

def completePost (h : Hidden G) (F : Finset (Edge G)) (p : Prediction G) : Prop :=
  p.pending.card ≤ 2^32*n*L n ∧ mistakes h F p ≤ predictionErrorFactor*n*L n

instance (h : Hidden G) (F : Finset (Edge G)) (p : Prediction G) : Decidable (completePost h F p) := by
  unfold completePost; infer_instance

theorem prediction_plan_valid (h : Hidden G) (F : Finset (Edge G)) (large : largeInput n) :
    RetryPlan.Valid h (rare n) (completePost h F) (requiredFactor*L n) (predictionPlan F) := by
  obtain ⟨hn,largeL,afford,nlow,_⟩ := large
  let l := L n
  have lp : 1 ≤ l := (by decide : 1 ≤ 2).trans (two_le_L hn)
  have ⟨bandSize,keys⟩ := band_entry lp
  have dense := densePhase_from_public h F hn (by omega)
  have mc : midCount l ≤ midCountFactor*l := by
    have lm := mid_count lp
    have power := Real.one_le_rpow (by exact_mod_cast lp : (1:ℝ)≤l) (by norm_num : (0:ℝ) ≤ 6/7)
    exact_mod_cast (le_mul_of_one_le_right (by positivity : (0:ℝ)≤midCount l) power).trans lm
  have total : 51*l + (midCount l + 64*bandCount l) ≤ requiredFactor*l := by
    unfold requiredFactor
    have z := Nat.mul_le_mul_left 64 keys
    nlinarith only [mc,z]
  let cost := 51*l + (midCount l + 64*bandCount l)
  have eq : requiredFactor*l = cost+(requiredFactor*l-cost) := by dsimp only [cost]; omega
  change RetryPlan.Valid _ _ _ (requiredFactor*l) _
  rw [eq]
  apply RetryPlan.valid_weaken
  apply RetryPlan.valid_bind dense _ _ (fun p hp => ?_)
  have mid := middle_phase h F p hn largeL afford hp.1 hp.2.1
  apply RetryPlan.valid_bind mid _ _ (fun z hz => ?_)
  have last := bands_valid h F z (bandCount l) hn nlow (hz.1.trans hp.1) hz.2.1
    (hz.2.1.trans (Nat.mul_le_mul_left n bandSize))
  apply RetryPlan.valid_mono last
  rintro out ⟨_,small,errors⟩
  have sum := (band_error_sum l (bandCount l)).trans (Nat.add_le_add_right keys _)
  refine ⟨small.trans_eq (by ring),?_⟩
  have price := Nat.mul_le_mul_left (64*256*lowErrorFactor*n) sum
  have first := hp.2.2
  have next := hz.2.2
  change mistakes h F out ≤ predictionErrorFactor*n*l
  unfold predictionErrorFactor
  nlinarith only [errors,price,first,next]

def completeAttempt (F : Finset (Edge G)) : FiniteProgram G (Option (Edge G → Bool)) :=
  let plan := RetryPlan.execute (predictionPlan F) (requiredFactor*L n) (tryFactor*L n)
  plan.bind fun o => match o with
    | none => .done none
    | some p => if p.pending.card ≤ 2^32*n*L n then
        (Schedule.fill p.direction (edgeList p.pending)).map some
      else .done none

private theorem fill_cap (pred : Edge G → Bool) (es : List (Edge G)) :
    maxQueries (Schedule.fill pred es) ≤ es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change 1+max _ _ ≤ es.length+1
    exact (Nat.add_le_add_left (max_le ((map_max ..).trans ih) ((map_max ..).trans ih)) 1).trans_eq (Nat.add_comm ..)

theorem complete_attempt_cap (F : Finset (Edge G)) :
    maxQueries (completeAttempt F) ≤ predictionQueryFactor*n*L n := by
  apply (bind_max _ _ (2^32*n*L n) ?_).trans
  · have cap := RetryPlan.execute_cap (predictionPlan F) (requiredFactor*L n) (tryFactor*L n) _ (prediction_plan_cap F)
    apply (Nat.add_le_add_right cap _).trans_eq
    unfold predictionQueryFactor; ring
  · intro o
    cases o with
    | none => exact Nat.zero_le _
    | some z =>
      dsimp only; split
      next small => exact (map_max ..).trans ((fill_cap ..).trans ((edgeList_length _).le.trans small))
      next => exact Nat.zero_le _

private theorem attempt_exhaustion (h : Hidden G) (F : Finset (Edge G)) (large : largeInput n) :
    let alg := RetryPlan.execute (predictionPlan F) (requiredFactor*L n) (tryFactor*L n)
    mean h alg (fun o => o.elim 1 fun x => if completePost h F x then 0 else 1) ≤ 1/((n:ℝ)+1)^2 := by
  classical
  let l := L n
  have a := RetryPlan.execute_risk h (rare n) (by unfold rare; positivity) _ _ _ (tryFactor*l)
    (prediction_plan_valid h F large)
  have b := attempt_budget requiredFactor 4 l n (Nat.le_pow_clog (by decide) _)
  apply a.trans
  apply (add_le_add_left b _).trans
  obtain ⟨hn,_,_,_,small⟩ := large
  have hl : l ≤ n+2 := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (Nat.lt_two_pow_self.le)
  have tmax : tryFactor*l ≤ (n+2)^2 := (Nat.mul_le_mul (small.trans (Nat.le_add_right n 2)) hl).trans_eq (sq _).symm
  have big : (1:ℝ) ≤ n+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have pos : 0 < (n:ℝ)+2 := by positivity
  have tR : ((tryFactor*l:ℕ):ℝ) ≤ (n+2:ℝ)^2 := by exact_mod_cast tmax
  have leak : (tryFactor*l:ℕ)*rare n ≤ 1/(n+2:ℝ)^4 := by
    unfold rare; rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    apply (mul_le_mul_of_nonneg_right tR (by positivity)).trans
    rw [← pow_add,one_mul]
    exact pow_le_pow_right₀ big (by decide : 2+4 ≤ 28)
  have bound : 1/(n+2:ℝ)^4 + ((n+2:ℝ)^4)⁻¹ ≤ 1/((n:ℝ)+1)^2 := by
    rw [← one_div]
    field_simp
    nlinarith [sq_nonneg (n:ℝ),pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3,pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4]
  exact (add_le_add_right leak _).trans bound

theorem complete_attempt_accuracy (h : Hidden G) (large : largeInput n) :
    mean h (completeAttempt (Repair.allEdges G)) (failedPrediction h (predictionErrorFactor*n*L n)) ≤
      1/((n:ℝ)+1)^2 := by
  classical
  let F := Repair.allEdges G
  rw [completeAttempt,mean_bind]
  apply le_trans _ (attempt_exhaustion h F large)
  apply eval_mono
  intro o
  cases o with
  | none => rfl
  | some z =>
    simp only [Option.elim_some]
    split
    next small =>
      rw [mean_map,mean,Schedule.eval_fill,zero_mul,zero_add]
      let solved := fun e : Edge G => if e ∈ edgeList z.pending then h.answer e else z.direction e
      have eq : Schedule.errorCount h F solved = mistakes h F z := by
        unfold Schedule.errorCount mistakes
        congr 1
        ext e
        have mem : e ∈ edgeList z.pending ↔ e ∈ z.pending := by rw [← List.mem_toFinset,edgeList_set]
        by_cases inside : e ∈ z.pending <;> simp [solved,mem,inside]
      change (if predictionErrorFactor*n*L n < Schedule.errorCount h F solved then (1:ℝ) else 0) ≤ _
      by_cases ok : mistakes h F z ≤ predictionErrorFactor*n*L n
      · simp only [eq,if_neg (Nat.not_lt.mpr ok)]; split <;> norm_num
      · simp [eq,Nat.lt_of_not_ge ok,completePost,ok]
    next large =>
      have bad : ¬completePost h F z := fun hp => large hp.1
      simp [mean,eval,failedPrediction,bad]

end OptimalSorting.HighProbability
