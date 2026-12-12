import OptimalSorting.HighProbabilityRepair
import OptimalSorting.HighProbabilityRestart

/-! Compose a public complete-prediction attempt, capped repair, fresh retries
and deterministic fallback. The accuracy requirement is a probability under
the fixed input and counts missing predictions as failures. -/
namespace OptimalSorting.HighProbability
open Model FiniteProgram GeneralizedSorting Phases
variable {n : ℕ} {G : Graph n} {α β : Type}

theorem translate_max (p : QueryProgram (Repair.graph G) α) :
    maxQueries (Repair.translate p) ≤ p.queryCount := by
  induction p with
  | ret => rfl
  | flip k ih =>
    simp only [Repair.translate,maxQueries,Finset.sup_le_iff,QueryProgram.queryCount]
    intro i _
    fin_cases i
    · exact (ih 0).trans (le_max_left ..)
    · exact (ih 1).trans (le_max_right ..)
  | ask e k ih =>
    simp only [Repair.translate,Repair.askLegal,QueryProgram.queryCount]
    split <;> simp only [maxQueries,Bool.not_false,Bool.not_true]
    · exact Nat.add_le_add_left (max_le_max (ih false) (ih true)) 1
    · rw [max_comm]
      exact Nat.add_le_add_left (max_le_max (ih false) (ih true)) 1

theorem translate_mean [Fintype α] (h : Hidden G) (p : QueryProgram (Repair.graph G) α) (f : α → ℝ) :
    mean h (Repair.translate p) f = finiteExpect (p.law (fun q => q.answer (Repair.hidden h))) f := by
  have eq := Repair.translate_costLaw h p Prod.fst f 0 f (fun v _ => by simp)
  rwa [QueryProgram.costLaw_value,eq_comm] at eq

def finishAttempt (allowance : ℕ) (pred : Edge G → Bool) : FiniteProgram G (Option (List (Vertex n))) :=
  (Repair.translate (repairAttempt pred 3 allowance)).map (Option.map Repair.toList)

theorem finish_exact (h : Hidden G) (allowance : ℕ) (pred : Edge G → Bool) :
    Sure h (fun o => ∀ x, o = some x → x = h.order) (finishAttempt allowance pred) := by
  classical
  rw [sure_iff,finishAttempt,mean_map,translate_mean]
  let p := (repairAttempt pred 3 allowance).law (fun q => q.answer (Repair.hidden h))
  have good (o : Option (Equiv.Perm (Fin n))) (ho : o ∈ p.support) :
      ∀ x, o.map Repair.toList = some x → x = h.order := by
    intro x hx
    cases o with
    | none => simp at hx
    | some y =>
      have eq := cappedRepair_correct (Repair.prediction pred) (Repair.hidden h) _ _ _
        (Repair.prediction_covers pred) y ho
      simpa [eq,Repair.toList_exact] using hx.symm
  apply le_antisymm
  · exact (finiteExpect_mono_support p (fun o ho => (if_pos (good o ho)).le)).trans_eq (finiteExpect_const ..)
  · apply (finiteExpect_const p 0).symm.le.trans
    apply finiteExpect_mono_support
    intro o _; split <;> norm_num

theorem finish_failure (h : Hidden G) (allowance : ℕ) (pred : Edge G → Bool)
    (good : Schedule.errorCount h (Repair.allEdges G) pred ≤ allowance) :
    mean h (finishAttempt allowance pred) (fun o => if o.isNone then 1 else 0) ≤ 2/((n:ℝ)+1)^3 := by
  classical
  rw [finishAttempt,mean_map,translate_mean]
  have eq (o : Option (Equiv.Perm (Fin n))) :
      (if (o.map Repair.toList).isNone then (1:ℝ) else 0) = (if o = none then 1 else 0) := by cases o <;> simp
  simp_rw [eq]
  rw [← pmf_point_expectation]
  simpa only [div_eq_mul_inv,Nat.cast_add,Nat.cast_one] using repair_attempt_failure h pred 3 allowance good

def sortAttempt (front : FiniteProgram G (Option (Edge G → Bool))) (allowance : ℕ) :=
  front.bind fun o => o.elim (.done none) (finishAttempt allowance)

def withFallback (front : FiniteProgram G (Option (Edge G → Bool))) (allowance : ℕ) :=
  restart (sortAttempt front allowance) (ofFixed (fun _ => false) (Model.fallback G) 0) n

theorem withFallback_exact (h : Hidden G) (front : FiniteProgram G (Option (Edge G → Bool))) (a : ℕ) :
    Sure h (· = h.order) (withFallback front a) := by
  classical
  apply restart_exact
  · rw [sure_iff,sortAttempt,mean_bind]
    conv_rhs => rw [← mean_const h front 0]
    congr 1
    funext o
    cases o with
    | none => simp [mean,eval]
    | some pred => exact (sure_iff ..).mp (finish_exact h a pred)
  · rw [sure_iff,mean,eval_fixed,fallback_exact]
    simp

theorem attempt_max (front : FiniteProgram G (Option (Edge G → Bool))) (a : ℕ) :
    maxQueries (sortAttempt front a) ≤ maxQueries front + repairCap n 3 a := by
  apply bind_max
  intro o
  cases o with
  | none => exact Nat.zero_le _
  | some pred =>
    apply (bind_max (Repair.translate (repairAttempt pred 3 a)) (fun o => FiniteProgram.done (o.map Repair.toList)) 0 (fun _ => Nat.zero_le 0)).trans
    simpa only [Nat.add_zero] using (translate_max _).trans (repair_attempt_queries pred 3 a)

def failedPrediction (h : Hidden G) (a : ℕ) (o : Option (Edge G → Bool)) : ℝ :=
  o.elim 1 fun pred => if a < Schedule.errorCount h (Repair.allEdges G) pred then 1 else 0

theorem attempt_failure (h : Hidden G) (front : FiniteProgram G (Option (Edge G → Bool))) (a : ℕ) :
    mean h (sortAttempt front a) (fun o => if o.isNone then 1 else 0) ≤
      mean h front (failedPrediction h a) + 2/((n:ℝ)+1)^3 := by
  rw [sortAttempt,mean_bind,← mean_const h front (2/((n:ℝ)+1)^3),← mean_add]
  apply eval_mono
  intro o
  cases o with
  | none => simp [failedPrediction,mean,eval]; positivity
  | some pred =>
    by_cases ha : Schedule.errorCount h (Repair.allEdges G) pred ≤ a
    · simpa [failedPrediction,Nat.not_lt.mpr ha] using finish_failure h a pred ha
    · have one : mean h (finishAttempt a pred) (fun o => if o.isNone then 1 else 0) ≤ 1 := by
        apply le_trans (b := mean h (finishAttempt a pred) (fun _ => (1:ℝ))) _ (mean_const ..).le
        apply eval_mono; intro x; split <;> norm_num
      simp only [failedPrediction,Option.elim_some,if_pos (Nat.lt_of_not_ge ha)]
      exact one.trans (le_add_of_nonneg_right (by positivity))

/-- A public prediction program with the two stated bounds suffices for
the inverse-power physical-query tail. The program and its number of
retries are independent of the requested confidence exponent. -/
theorem sorting_from_prediction (h : Hidden G) (hn : 2 ≤ n)
    (front : FiniteProgram G (Option (Edge G → Bool))) (A B c : ℕ) (hc : c ≤ n)
    (cap : maxQueries front ≤ B*n*L n)
    (accuracy : mean h front (failedPrediction h (A*n*L n)) ≤ 1 / ((n:ℝ)+1)^2) :
    let sorter := withFallback front (A*n*L n)
    Sure h (· = h.order) sorter ∧ mean h (measureQueries sorter 0)
      (fun v => if c*((B+2*A+20)*n*L n) < v.2 then 1 else 0) ≤ ((n:ℝ)^c)⁻¹ := by
  refine ⟨withFallback_exact ..,restart_inverse_power _ _ _ _ _ hc ?_ ?_⟩
  · have upper := (attempt_max front (A*n*L n)).trans (Nat.add_le_add cap (repair_cap_linear n 3 A hn))
    exact upper.trans_eq (by ring)
  · apply (attempt_failure ..).trans
    apply (add_le_add_right accuracy _).trans
    have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have nn : 0 < (n:ℝ)+1 := by positivity
    field_simp
    nlinarith [sq_nonneg (n:ℝ),pow_nonneg np.le 3]

end OptimalSorting.HighProbability
