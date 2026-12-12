import OptimalSorting.HighProbabilityUniform
import OptimalSorting.RandomBitTheorem

/-! Worst-case draw budgets for the actual local calls, including their tests. -/
namespace OptimalSorting.HighProbability
open Model FiniteProgram Phases Partial PairParameters Finset Incidences DenseNode DrawWork Coarse
variable {n : ℕ} {G : Graph n} {α : Type}

def validationLimit (n : ℕ) := (2240*n^2*(n+2))*n^2
def localLimit (n : ℕ) := predictorLimit n+4*pairLimit n+validationLimit n

theorem limit_draws (p : FiniteProgram G α) (b : ℕ) : work (limit p b) ≤ work p := by
  induction p generalizing b with
  | done => rfl
  | ask e k ih =>
    cases b with
    | zero => exact Nat.zero_le _
    | succ b => exact max_le_max (ih false b) (ih true b)
  | draw d hd k ih =>
    apply Nat.add_le_add_left
    exact Finset.sup_mono_fun (fun i _ => ih i b)

private theorem check_draws (F J : Finset (Edge G)) (pred : Edge G → Bool) (t : ℕ) :
    work (checkNode F pred t J) ≤ validationLimit n := by
  unfold checkNode validate
  split
  next yes =>
    let m := (edgeList (F \ J)).length
    have size : m ≤ n^2 := (edgeList_length _).le.trans (edge_count _)
    apply (bind_bound _ _ 0 (fun _ => (map_bound ..).trans (fixed_zero ..).le)).trans
    rw [Nat.add_zero]
    apply (vector_bound ..).trans
    rw [slot_bound]
    exact Nat.mul_le_mul ((ceil_self ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ size) (L_upper n))) size
  next => exact Nat.zero_le _

private theorem trial_draws (p : FiniteProgram G α) (budget : ℕ) (keep : α → Bool)
    (test : α → FiniteProgram G Bool) (K : ℕ) (ht : ∀ x, work (test x) ≤ K) :
    work (trial p budget keep test) ≤ work p + K := by
  apply (bind_bound _ _ K ?_).trans (Nat.add_le_add_right (limit_draws ..) _)
  intro o
  cases o with
  | none => exact Nat.zero_le _
  | some x =>
    dsimp only; split
    · exact (map_bound ..).trans (ht x)
    · exact Nat.zero_le _

private theorem node_draws (F : Finset (Edge G)) (pred : Edge G → Bool) (cut q M : ℕ)
    (hM : M ≤ (2*(n+1))^7) : work (nodeFilter pred cut q M F) ≤ pairLimit n := by
  unfold nodeFilter; dsimp only; split
  next h => exact seed_work _ _ _ _ _ h.2.1 h.2.2 (density_bounds F h.2.2).2.1 hM
  next => exact Nat.zero_le _

private theorem preliminary_draws (F : Finset (Edge G)) (hn : 0<n) :
    work (preliminary F) ≤ predictorLimit n+pairLimit n := by
  let d := F.card ⌈/⌉ n
  have hd : d ≤ n := (density_bounds F hn).2.1
  have small : DenseBlock.unitScale d ≤ 2*(n+1) := by
    unfold DenseBlock.unitScale; rw [pow_succ,Nat.mul_comm]
    apply Nat.mul_le_mul_left
    apply (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)).trans
    by_cases hz : d=0
    · simp [hz]
    · exact (Nat.pow_log_le_self 2 hz).trans (by omega)
  exact (bind_bound _ _ _ (fun _ => (map_bound ..).trans (node_draws _ _ _ _ _ (Nat.pow_le_pow_left small 7)))).trans
    (Nat.add_le_add_right (predictor_work F) _)

private theorem rate_draws (F : Finset (Edge G)) (rate : ℕ → ℕ) (k : ℕ) :
    work (ratePredictor F rate k) ≤ (128*coarseDenominator^2*n)*n^2+k*pairLimit n := by
  unfold ratePredictor; split
  next hF =>
    split
    next hn =>
      dsimp only; split
      next hd =>
        let d := F.card ⌈/⌉ n
        have step (xs j) (U : Restricted (predictArray F (orderPredict xs) d).allSlots) :
            work (rateStages (predictArray F (orderPredict xs) d) hd hn rate j U) ≤ pairLimit n := by
          let a := predictArray F (orderPredict xs) d
          have ha : a.edges.length ≤ n^2 := (edgeList_length F).le.trans (edge_count F)
          have hh := input_limits (density_bounds F hn).2.1 (a.width/ordinaryDivisor) (rate j)
          apply uniformPair_work _ _ _ _ _ _ _ _ _ _ _ _ _ ha hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1
          exact (screen_work a U.val U.property hd ha hh.1 flagDraws hh.2.2.2.2.2).1
        have he : work (edgeDraw F hF) ≤ n^2 := (map_bound ..).trans ((slot_bound ..).le.trans
          ((edgeList_length F).le.trans (edge_count F)))
        have hc := (onDraw_bound _ (coarse G F)).trans ((vector_bound ..).trans (Nat.mul_le_mul_left (sampleSize coarseDenominator n) he))
        exact (bind_bound _ _ _ (fun xs => (map_bound ..).trans (three_work _ _ _ (step xs) k))).trans
          (Nat.add_le_add_right hc _)
      next => exact Nat.zero_le _
    next => exact Nat.zero_le _
  next => exact Nat.zero_le _

namespace RetryPlan

def DrawCapped (b : ℕ) : RetryPlan G σ α → Prop
  | .done _ => True
  | .call a k => work a ≤ b ∧ ∀ x, DrawCapped b (k x)

theorem draw_bind (p : RetryPlan G σ α) (f : α → RetryPlan G σ β) (b : ℕ)
    (hp : DrawCapped b p) (hf : ∀ x, DrawCapped b (f x)) : DrawCapped b (p.bind f) := by
  induction p with
  | done x => exact hf x
  | call a k ih => exact ⟨hp.1,fun x => ih x (hp.2 x)⟩

end RetryPlan

private theorem local_call (p : FiniteProgram G (Option (Prediction G))) (hp : work p ≤ localLimit n) :
    RetryPlan.DrawCapped (localLimit n) (runCall p) :=
  ⟨(map_bound ..).trans ((limit_draws ..).trans hp),fun _ => trivial⟩

private theorem validated_draws (F : Finset (Edge G)) (cand : FiniteProgram G (Prediction G)) (b t : ℕ) :
    work (validated F cand b t) ≤ work cand+validationLimit n :=
  trial_draws cand b (fun z => decide (8*z.pending.card ≤ 7*F.card))
    (fun z => checkNode F z.direction t z.pending) (validationLimit n)
    (fun z => check_draws F z.pending z.direction t)

theorem preliminary_local (F : Finset (Edge G)) (hn : 0<n) (b t : ℕ) :
    RetryPlan.DrawCapped (localLimit n) (runCall (validated F (preliminary F) b t)) := by
  apply local_call
  apply (validated_draws F (preliminary F) b t).trans
  have g := preliminary_draws F hn
  unfold localLimit; omega

theorem rate_local (F : Finset (Edge G)) (rate : ℕ → ℕ) (k b t : ℕ) (hk : k≤4) :
    RetryPlan.DrawCapped (localLimit n) (runCall (validated F (ratePredictor F rate k) b t)) := by
  apply local_call
  apply (validated_draws F (ratePredictor F rate k) b t).trans
  have g := rate_draws F rate k
  have m := Nat.mul_le_mul_right (pairLimit n) hk
  unfold localLimit predictorLimit; omega

theorem node_local (F : Finset (Edge G)) (pred : Edge G → Bool) (r ρ : ℕ) :
    RetryPlan.DrawCapped (localLimit n) (nodePlan F pred r ρ) := by
  apply local_call
  apply (map_bound ..).trans
  apply (trial_draws _ _ _ _ _ (fun J => check_draws F J pred _)).trans
  have bound : nodeScale n ≤ (2*(n+1))^7 := by
    have u := Nat.pow_le_pow_left (L_upper n) 2
    have v := Nat.pow_le_pow_right (by omega : 0<n+1) (by decide : 2≤7)
    unfold nodeScale; rw [mul_pow]; norm_num; nlinarith only [u,v,Nat.zero_le (n^2),Nat.zero_le n]
  have g := node_draws F pred (nodeCutoff n) (16*Dense.Q (r+1)) _ bound
  unfold localLimit; omega

end OptimalSorting.HighProbability
