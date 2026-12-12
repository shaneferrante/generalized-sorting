import OptimalSorting.HighProbabilityDraws

/-! A single polynomial bounds the fair bits consumed by the stronger sorter
on every execution, including all retries, aborted calls, and rescue. -/
namespace OptimalSorting.HighProbability
open Model FiniteProgram Phases Partial PairParameters Finset DrawWork FairCompiler GeneralizedSorting
variable {n : ℕ} {G : Graph n} {α : Type}

private theorem refine_draws (pred : Edge G → Bool) (ρ r : ℕ) (F : Finset (Edge G)) :
    RetryPlan.DrawCapped (localLimit n) (refinePlan pred ρ r F) := by
  induction r generalizing F with
  | zero => trivial
  | succ r ih =>
    apply RetryPlan.draw_bind _ _ _ (node_local ..) (fun z => ?_)
    apply RetryPlan.draw_bind _ _ _ (ih _) (fun A => ?_)
    exact RetryPlan.draw_bind _ _ _ (ih _) (fun _ => trivial)

private theorem chain_draws (hn : 0<n) (k : ℕ) (p : Prediction G) : RetryPlan.DrawCapped (localLimit n) (chain k p) := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    rw [chain]; split
    · exact RetryPlan.draw_bind _ _ _ (preliminary_local _ hn _ _) (fun _ => ih _)
    · trivial

private theorem denseBlock_draws (hn : 0<n) (F : Finset (Edge G)) (r ρ : ℕ) :
    RetryPlan.DrawCapped (localLimit n) (denseBlockPlan F r ρ) := by
  apply RetryPlan.draw_bind _ _ _ (chain_draws hn ..) (fun p => ?_)
  exact RetryPlan.draw_bind _ _ _ (refine_draws ..) (fun _ => trivial)

private theorem densePhase_draws (hn : 0<n) (j k : ℕ) (p : Prediction G) :
    RetryPlan.DrawCapped (localLimit n) (densePhasePlan j k p) := by
  induction k generalizing j p with
  | zero => trivial
  | succ k ih =>
    rw [densePhasePlan]; split
    · exact RetryPlan.draw_bind _ _ _ (denseBlock_draws hn ..) (fun _ => ih ..)
    · trivial

private theorem rounds_draws (pick : Finset (Edge G) → PredictPlan G (Prediction G)) (stop k : ℕ)
    (p : Prediction G) (cap : ∀ f, RetryPlan.DrawCapped (localLimit n) (pick f)) :
    RetryPlan.DrawCapped (localLimit n) (roundsPlan pick stop k p) := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    rw [roundsPlan]; split
    · exact RetryPlan.draw_bind _ _ _ (cap _) (fun _ => ih _)
    · trivial

private theorem bands_draws (k : ℕ) (p : Prediction G) : RetryPlan.DrawCapped (localLimit n) (bands k p) := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih => exact RetryPlan.draw_bind _ _ _ (rounds_draws _ _ _ _ (fun _ => rate_local _ _ _ _ _ (by decide))) ih

private theorem prediction_plan_draws (hn : 0<n) (F : Finset (Edge G)) :
    RetryPlan.DrawCapped (localLimit n) (predictionPlan F) := by
  apply RetryPlan.draw_bind _ _ _ (densePhase_draws hn ..) (fun z => ?_)
  exact RetryPlan.draw_bind _ _ _ (rounds_draws _ _ _ _ (fun _ => rate_local _ _ _ _ _ (by decide))) (bands_draws _)

namespace RetryPlan

theorem execute_draws (p : RetryPlan G σ α) (required attempts budget : ℕ) (cap : DrawCapped budget p) :
    work (execute p required attempts) ≤ attempts*budget := by
  apply (map_bound _ _).trans
  have bound (s : State G σ α) (t : ℕ) (hs : DrawCapped budget s.2) :
      work (HighProbability.advance tick t s) ≤ t*budget := by
    induction t generalizing s with
    | zero => simp [HighProbability.advance,work]
    | succ t ih =>
      obtain ⟨k,p⟩ := s
      cases p with
      | done x => exact (ih (k,.done x) trivial).trans ((Nat.le_add_right (t*budget) budget).trans_eq (Nat.succ_mul ..).symm)
      | call a f =>
        change work (((a.map _).bind _)) ≤ _
        rw [FiniteProgram.map,ColumnDraw.bind_assoc]
        apply (bind_bound a _ (t*budget) ?_).trans ((Nat.add_le_add_right hs.1 _).trans_eq
          ((Nat.add_comm ..).trans (Nat.succ_mul ..).symm))
        intro o; cases o with
        | none => exact ih (k,.call a f) hs
        | some x => exact ih (k-1,f x) (hs.2 x)
  exact bound _ _ cap

end RetryPlan

private theorem complete_draws (F : Finset (Edge G)) (hn : 0<n) :
    work (completeAttempt F) ≤ tryFactor*(n+2)*localLimit n := by
  have fill (pred : Edge G → Bool) (es : List (Edge G)) : work (Schedule.fill pred es) ≤ 0 := by
    induction es with
    | nil => rfl
    | cons e es ih => exact max_le ((map_bound ..).trans ih) ((map_bound ..).trans ih)
  apply (bind_bound _ _ 0 ?_).trans
  · rw [Nat.add_zero]
    exact (RetryPlan.execute_draws _ _ _ _ (prediction_plan_draws hn F)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (L_upper n)))
  · intro o
    cases o with
    | none => rfl
    | some p =>
      dsimp only; split
      · exact (map_bound ..).trans (fill ..)
      · rfl

private theorem finish_draws (pred : Edge G → Bool) (a : ℕ) : work (finishAttempt a pred) ≤ repairLimit n := by
  apply (map_bound ..).trans ((translated_work _).trans _)
  apply Nat.mul_le_mul_left
  apply (cappedRepair_bits ..).trans
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul _ (rejectionBits_le _)
  unfold repairTrials
  have bound : Nat.clog 2 (n+1) ≤ n+1 := (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  omega

private theorem restart_draws (p : FiniteProgram G (Option α)) (q : FiniteProgram G α) (k : ℕ) :
    work (restart p q k) ≤ k*work p+work q := by
  induction k with
  | zero => simp [restart]
  | succ k ih =>
    apply (bind_bound _ _ (k*work p+work q) ?_).trans_eq
    · rw [Nat.succ_mul]; ring
    · intro o; cases o with
      | none => exact ih
      | some => exact Nat.zero_le _

def totalDraws (n : ℕ) := n*(tryFactor*(n+2)*localLimit n+repairLimit n)

theorem ideal_draws (G : Graph n) (hn : 0<n) : work (ideal G) ≤ totalDraws n := by
  have rest (o : Option (Edge G → Bool)) :
      work (o.elim (.done none) (finishAttempt (predictionErrorFactor*n*L n))) ≤ repairLimit n := by
    cases o with
    | none => exact Nat.zero_le _
    | some pred => exact finish_draws pred _
  have a := (bind_bound (completeAttempt (Repair.allEdges G)) _ _ rest).trans
    (Nat.add_le_add_right (complete_draws _ (by omega)) _)
  apply (restart_draws ..).trans
  rw [fixed_zero,Nat.add_zero]
  exact Nat.mul_le_mul_left _ a

theorem sorter_bit_depth (G : Graph n) : bitDepth (sorter G) ≤ totalDraws n*(n+32+totalDraws n) := by
  unfold sorter; split
  next big =>
    have hwork := ideal_draws G (by have := big.1; omega)
    apply (compiled_bits ..).trans
    rw [fallback_depth,Nat.add_zero]
    exact Nat.mul_le_mul hwork (Nat.add_le_add_left hwork _)
  next => rw [fallback_depth]; exact Nat.zero_le _

theorem polynomial_draws : ∃ P : Polynomial ℕ, ∀ n, totalDraws n = P.eval n := by
  let x : Polynomial ℕ := Polynomial.X
  let seed := (32*512^2*28)*(2*(x+1))^14*(x+2)
  let H := 1+x+x^2+2*x+2*x^2+2240*x*(x+2)+Polynomial.C flagDraws+seed
  let pass := H*(H*H)+H*H
  let pair := H*(H+H*H)+(pass+pass)
  let pred := (128*(Polynomial.C coarseDenominator)^2*x)*x^2+3*pair
  let test := (2240*x^2*(x+2))*x^2
  let localBudget := pred+4*pair+test
  let repair := 2*((x+1)^3*(9*(x+1)*x^2))
  let draws := x*(Polynomial.C tryFactor*(x+2)*localBudget+repair)
  refine ⟨draws,?_⟩
  intro n
  simp only [draws,localBudget,test,pred,pair,pass,H,seed,repair,x,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_pow,Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_C,totalDraws,localLimit,validationLimit,
    predictorLimit,pairLimit,sampleLimit,passLimit,seedLimit,repairLimit]
  norm_num

/-- Public bound for all tape cursors, graphs, and hidden orders. -/
theorem polynomial_coins : ∃ P : Polynomial ℕ, ∀ n (G : Graph n), bitDepth (sorter G) ≤ P.eval n := by
  obtain ⟨D,hD⟩ := polynomial_draws
  refine ⟨D*(Polynomial.X+32+D),?_⟩
  intro n G
  simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat,← hD]
    using sorter_bit_depth G

end OptimalSorting.HighProbability
