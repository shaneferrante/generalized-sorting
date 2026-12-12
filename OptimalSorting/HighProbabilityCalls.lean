import OptimalSorting.HighProbabilityPlan
import OptimalSorting.HighProbabilityMiddle
import OptimalSorting.HighProbabilityRefinement

namespace OptimalSorting.HighProbability
open Model FiniteProgram Incidences Finset Partial PairParameters Phases
variable {n : ℕ} {G : Graph n} {α β : Type}

private theorem limit_full (p : FiniteProgram G α) (b : ℕ) (cap : maxQueries p ≤ b) :
    limit p b = p.map some := by
  induction p generalizing b with
  | done => rfl
  | ask e k ih =>
    have hq : 1+max (maxQueries (k false)) (maxQueries (k true)) ≤ b := cap
    cases b with
    | zero => omega
    | succ b =>
      change .ask e (fun v => limit (k v) b) = FiniteProgram.ask e fun v => (k v).map some
      congr 1; funext v
      apply ih
      cases v <;> omega
  | draw d hd k ih =>
    change .draw d hd (fun i => limit (k i) b) = FiniteProgram.draw d hd fun i => (k i).map some
    congr 1; funext i; exact ih i _ ((Finset.le_sup (f := fun j => maxQueries (k j)) (mem_univ i)).trans cap)

private theorem map_map_program (p : FiniteProgram G α) (f : α → β) (g : β → γ) :
    (p.map f).map g = p.map (g ∘ f) := by unfold FiniteProgram.map; rw [ColumnDraw.bind_assoc]; rfl

def bounded (a : FiniteProgram G (Option α)) (b : ℕ) := (limit a b).map Option.join

theorem bounded_cap (a : FiniteProgram G (Option α)) (b : ℕ) : maxQueries (bounded a b) ≤ b :=
  (map_max ..).trans (limit_queries ..)

theorem bounded_full (a : FiniteProgram G (Option α)) (b : ℕ) (cap : maxQueries a ≤ b) : bounded a b = a := by
  rw [bounded,limit_full a b cap,map_map_program]
  clear cap
  induction a with
  | done => rfl
  | ask e k ih => exact congrArg (FiniteProgram.ask e) (funext ih)
  | draw d hd k ih => exact congrArg (FiniteProgram.draw d hd) (funext ih)

private theorem limit_post (p : FiniteProgram G α) (P : α → Prop) (hp : Ensures P p) (b : ℕ) :
    Ensures (fun o => ∀ x, o = some x → P x) (limit p b) := by
  induction p generalizing b with
  | done x => rintro _ ⟨⟩; exact hp
  | draw d hd k ih => exact fun i => ih i (hp i) _
  | ask e k ih =>
    cases b with
    | zero => simp [limit,Ensures]
    | succ b => exact fun v => ih v (hp v) _

theorem trial_post (p : FiniteProgram G α) (P : α → Prop) (hp : Ensures P p)
    (budget : ℕ) (keep : α → Bool) (test : α → FiniteProgram G Bool) :
    Ensures (fun o => ∀ x, o = some x → keep x ∧ P x) (trial p budget keep test) := by
  apply (ensures_bind ..).mpr
  apply ensures_mono _ (limit_post p P hp budget)
  intro o ho
  cases o with
  | none => simp [Ensures]
  | some z =>
    dsimp only
    split
    next yes =>
      apply (ensures_bind ..).mpr
      apply ensures_of_all
      intro b
      cases b <;> simp [Ensures,yes,ho z rfl]
    next => simp [Ensures]

abbrev PredictPlan (G : Graph n) (α : Type) := RetryPlan G (Prediction G) α

/-- One public limit for local calls, including validation. On histories with
a verified local cap, the extra comparison guard preserves the whole program. -/
def callFactor := 2240+(64*DenseBlock.denseQueries+16*(20+(8+2*sparseMaskConstant)*inheritedFactor)+
  64*(128*coarseDenominator^2+lowCostFactor)+64*(128*coarseDenominator^2+middleCost))

def runCall (p : FiniteProgram G (Option (Prediction G))) : PredictPlan G (Prediction G) :=
  .call (bounded p (callFactor*n)) RetryPlan.done

theorem call_capped (p : FiniteProgram G (Option (Prediction G))) :
    RetryPlan.Capped (callFactor*n) (runCall p) := ⟨bounded_cap .., fun _ => trivial⟩

def accepted (h : Hidden G) (F : Finset (Edge G)) (t : ℕ) (z : Prediction G) : Prop :=
  z.pending ⊆ F ∧ 8*z.pending.card ≤ 7*F.card ∧ mistakes h F z ≤ t

theorem validated_call (h : Hidden G) (F : Finset (Edge G)) (cand : FiniteProgram G (Prediction G))
    (b t : ℕ) (sub : Ensures (fun z => z.pending ⊆ F) cand) (ht : 0 < t)
    (cap : maxQueries (validated F cand b t) ≤ callFactor*n)
    (success : mean h (validated F cand b t) (fun o => if o.isNone then 1 else 0) ≤ 1/2) :
    RetryPlan.Valid h (rare n) (accepted h F t) 1 (runCall (validated F cand b t)) := by
  classical
  rw [runCall,bounded_full _ _ cap]
  apply RetryPlan.Valid.call 0 _ _ (accepted h F t) _ success (fun z hz => .done 0 z hz)
  apply le_trans _ (validated_sound h F cand b t ht)
  apply eval_mono_on
  apply ensures_mono _ (trial_post cand _ sub b _ _)
  intro v hv
  cases v with
  | none => rfl
  | some z =>
    have hz := hv _ rfl
    change decide (8*z.pending.card ≤ 7*F.card) = true ∧ z.pending ⊆ F at hz
    simp [accepted,hz.2,of_decide_eq_true hz.1]
    split_ifs <;> norm_num; omega

theorem preliminary_call (h : Hidden G) (F : Finset (Edge G)) (hn : 2 ≤ n)
    (active : DenseBlock.denseThreshold*(L n)^6 ≤ F.card ⌈/⌉ n) :
    RetryPlan.Valid h (rare n) (accepted h F (preliminaryAllowance n)) 1
      (runCall (validated F (preliminary F) (preliminaryBudget n) (preliminaryAllowance n))) := by
  obtain ⟨cap,success,_⟩ := preliminary_attempt h F hn active
  have hl := two_le_L hn
  apply validated_call _ _ _ _ _ (preliminary_subset _) (by unfold preliminaryAllowance; positivity) _ success
  apply cap.trans (Nat.mul_le_mul_right n ?_)
  unfold callFactor; omega

theorem low_call (h : Hidden G) (F : Finset (Edge G)) (hn : 2 ≤ n)
    (active : 2^32*L n ≤ F.card ⌈/⌉ n) (hd : F.card ⌈/⌉ n ≤ (L n)^2) (large : (L n)^3 ≤ n) :
    let D := F.card ⌈/⌉ n
    let t := lowAllowance n D
    RetryPlan.Valid h (rare n) (accepted h F t) 1 (runCall (validated F (lowCandidate F) (lowBudget n) t)) := by
  obtain ⟨cap,success,_⟩ := low_attempt h F hn active hd large
  have hl := two_le_L hn
  have spos : 0 < lowScale (F.card ⌈/⌉ n) (L n) := Nat.two_pow_pos _
  have cover := (ceilDiv_le_iff_le_mul spos).mp (le_refl (L n ⌈/⌉ lowScale (F.card ⌈/⌉ n) (L n)))
  have pos : 0 < L n ⌈/⌉ lowScale (F.card ⌈/⌉ n) (L n) := by
    by_contra! hz; rw [Nat.le_zero.mp hz,Nat.mul_zero] at cover; omega
  apply validated_call _ _ _ _ _ (rate_predictor_subset ..) (by unfold lowAllowance lowErrorFactor; positivity) _ success
  apply cap.trans
  dsimp only [lowBudget,callFactor]; rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right; omega

theorem middle_call (h : Hidden G) (F : Finset (Edge G)) (hn : 2 ≤ n)
    (active : 2^32*L n ≤ F.card ⌈/⌉ n) (high : (L n)^2 ≤ F.card ⌈/⌉ n)
    (afford : (F.card ⌈/⌉ n)*L n ≤ n) :
    let D := F.card ⌈/⌉ n
    let t := middleAllowance n D
    RetryPlan.Valid h (rare n) (accepted h F t) 1 (runCall (validated F (middleCandidate F) (middleBudget n) t)) := by
  obtain ⟨cap,success,_⟩ := middle_attempt h F hn active high afford
  have hden : 0 < denominator (F.card ⌈/⌉ n) 8 := Nat.two_pow_pos _
  apply validated_call _ _ _ _ _ (rate_predictor_subset ..) (by unfold middleAllowance stageErrorConstant; positivity) _ success
  apply cap.trans
  dsimp only [middleBudget,callFactor]; rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right; omega

def nodePlan (F : Finset (Edge G)) (pred : Edge G → Bool) (r ρ : ℕ) :=
  runCall ((recursiveAttempt F pred r ρ).map (Option.map fun J => (⟨J,pred⟩ : Prediction G)))

def nodeAccepted (h : Hidden G) (F : Finset (Edge G)) (pred : Edge G → Bool) (r ρ : ℕ) (z : Prediction G) :=
  z.pending.card ≤ allowedVolume F.card n (Dense.Q (r+1)) ∧
    (DenseNode.wrong h pred (F \ z.pending)).card ≤ allowedErrors n ρ (Dense.Q r)

theorem node_call (h : Hidden G) (F : Finset (Edge G)) (pred : Edge G → Bool) (r ρ : ℕ)
    (hn : 2 ≤ n) (hρ : 1 ≤ ρ) (hq : Dense.Q (r+1) ≤ L n)
    (inherited : (DenseNode.wrong h pred F).card ≤ inheritedCap n)
    (entry : (DenseNode.wrong h pred F).card ≤ allowedErrors n ρ (Dense.Q (r+1)))
    (afford : F.card*L n ≤ n*(n*ρ)) :
    RetryPlan.Valid h (rare n) (nodeAccepted h F pred r ρ) 1 (nodePlan F pred r ρ) := by
  classical
  let node := recursiveAttempt F pred r ρ
  let t := allowedErrors n ρ (Dense.Q r)
  let encode := fun J : Finset (Edge G) => (⟨J,pred⟩ : Prediction G)
  have x4 : 0 < Dense.Q r := Nat.two_pow_pos _
  have tmin : n*ρ ≤ t := by
    dsimp only [t,allowedErrors]
    have v := Nat.mul_le_mul_right ρ (Nat.le_mul_of_pos_left n (by decide : 0 < errorScale^2))
    exact v.trans (Nat.le_mul_of_pos_right _ (pow_pos x4 _))
  have ht : 0 < t := (Nat.mul_pos (by omega : 0<n) hρ).trans_le tmin
  have bound := recursive_cap F pred r ρ ht (afford.trans (Nat.mul_le_mul_left _ tmin))
  have cap : maxQueries (node.map (Option.map encode)) ≤ callFactor*n := by
    apply (map_max ..).trans (bound.trans ?_)
    dsimp only [callFactor,nodeBudget]; rw [← Nat.add_mul]; apply Nat.mul_le_mul_right; omega
  change RetryPlan.Valid h _ _ _ (runCall (node.map (Option.map encode)))
  rw [runCall,bounded_full _ _ cap]
  apply RetryPlan.Valid.call 0 _ _ (nodeAccepted h F pred r ρ) _ _ (fun z hz => .done _ _ hz)
  · rw [mean_map]
    apply le_trans _ (recursive_sound h F pred r ρ ht)
    apply eval_mono_on
    apply ensures_mono _ (trial_post _ _ (DenseNode.node_subset ..) _ _ _)
    intro o ho
    cases o with
    | none => rfl
    | some J =>
      have hv := (ho J rfl).1
      change decide (J.card ≤ allowedVolume F.card n (Dense.Q (r+1))) = true at hv
      simp [encode,nodeAccepted,of_decide_eq_true hv]
      split_ifs <;> norm_num; omega
  · rw [mean_map]
    have obs (o : Option (Finset (Edge G))) : (if (o.map encode).isNone then (1:ℝ) else 0) =
        (if o.isNone then 1 else 0) := by cases o <;> rfl
    simp_rw [obs]
    exact recursive_progress h F pred r ρ hn hρ hq inherited entry

end OptimalSorting.HighProbability
