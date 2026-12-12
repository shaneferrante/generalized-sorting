import OptimalSorting.HighProbabilityLowPairs

namespace OptimalSorting.HighProbability
open Model FiniteProgram Incidences Incidences.Array Partial PairParameters Phases Finset Real Coarse
variable {n : ℕ} {G : Graph n}

def ratePredictor (F : Finset (Edge G)) (rate : ℕ → ℕ) (k : ℕ) : FiniteProgram G (Prediction G) :=
  if hF : F.Nonempty then
    if hn : 0 < n then
      let D := F.card ⌈/⌉ n
      if hw : 0 < D then
        (coarseDraw F hF coarseDenominator).bind fun xs =>
          let a := predictArray F (orderPredict xs) D
          (runStages a.allSlots (rateStages a hw hn rate) k).map (finish a)
      else .done ⟨F,fun _ => false⟩
    else .done ⟨F,fun _ => false⟩
  else .done ⟨F,fun _ => false⟩

theorem rate_predictor_subset (F : Finset (Edge G)) (rate : ℕ → ℕ) (k : ℕ) :
    Ensures (fun p => p.pending ⊆ F) (ratePredictor F rate k) := by
  unfold ratePredictor
  split <;> try exact Subset.refl _
  split <;> try exact Subset.refl _
  dsimp only
  split <;> try exact Subset.refl _
  apply (ensures_bind ..).mpr
  apply ensures_of_all
  intro xs
  apply (ensures_bind ..).mpr
  apply ensures_of_all
  exact fun v => finish_subset _ _ _ v 

/-- Lift ordinary pair estimates to a procedure on the public edge list and
fresh coarse prediction. Up to four stages keep the mean deferral below one
third of the entry size, using the same coarse-order estimate as Lemma 1. -/
theorem rate_predictor_bounds (h : Hidden G) (F : Finset (Edge G)) (rate : ℕ → ℕ) (k : ℕ)
    (hk : k ≤ 4) (hn2 : 2 ≤ n) (active : 2^32*L n ≤ F.card ⌈/⌉ n)
    (hRate : ∀ j < k, 0 < rate j ∧ rate j ≤ n) (C E : ℝ)
    (body : ∀ xs : List (Vertex n),
      let D := F.card ⌈/⌉ n
      let a := predictArray F (orderPredict xs) D
      ∀ (hw : 0 < D) (hn : 0 < n), let p := runStages a.allSlots (rateStages a hw hn rate) k
        cost h p ≤ C ∧ mean h p (errors (initialBad a h)) ≤ E) :
    let alg := ratePredictor F rate k
    cost h alg ≤ 128*(coarseDenominator:ℝ)^2*n+C ∧
    mean h alg (fun z => (z.pending.card:ℝ)) ≤ (F.card:ℝ)/3 ∧
    mean h alg (fun z => (mistakes h F z:ℝ)) ≤ E := by
  let D := F.card ⌈/⌉ n
  let t := D/ordinaryDivisor
  have hn : 0 < n := by omega
  obtain ⟨hslots,hDn,hfd⟩ := density_bounds F hn
  have hl := two_le_L hn2
  have hD : 2^32 ≤ D := by dsimp only [D]; omega
  have hw : 0 < D := by omega
  have hsize : n*D ≤ 2*F.card := by
    have zz := Nat.mul_le_mul_left n (show 2 ≤ D by omega)
    change n*D ≤ F.card+n at hfd; omega
  have hF : F.Nonempty := card_pos.mp (by have := Nat.mul_pos hn hw; omega)
  let coarseP := coarseDraw F hF coarseDenominator
  let arr := fun xs => predictArray F (orderPredict xs) D
  let W := fun xs => initialBad (arr xs) h
  let pairs := fun xs => runStages (arr xs).allSlots (rateStages (arr xs) hw hn rate) k
  let alg := fun xs => (pairs xs).map (finish (arr xs))
  have ha (xs) : Active (arr xs) := ⟨hn2,hDn,(edgeList_length F).le.trans hslots,active⟩
  have prog : ratePredictor F rate k = coarseP.bind alg := by
    have hw' : 0 < F.card ⌈/⌉ n := hw
    unfold ratePredictor
    simp only [dif_pos hF,dif_pos hn,dif_pos hw']; rfl
  let b : ℝ := F.card*(1/(2:ℝ)^64)+8*n*ordinaryDivisor+8*n*t+1
  have vb (xs) : mean h (alg xs) (fun z => (z.pending.card:ℝ)) ≤
      4*(512*ordinaryDivisor*((W xs).card:ℝ)+b) := by
    rw [show alg xs = _ from rfl,mean_map]
    simp_rw [finished_volume]
    have cost₁ : 0 ≤ 512*ordinaryDivisor*((W xs).card:ℝ)+b := by dsimp only [b]; positivity
    apply (stages_held h _ _ _ _ cost₁ ?_).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) cost₁)
    intro j hj U
    have g := (rate_stage_bounds _ h (ha xs) rate j U (hRate j hj).1 (hRate j hj).2).held_mean
    apply g.trans
    have ww : ((U.val ∩ W xs).card:ℝ) ≤ (W xs).card := by exact_mod_cast card_le_card inter_subset_right
    have size : (U.val.card:ℝ) ≤ F.card := by
      exact_mod_cast (card_le_card U.property).trans ((card_range _).le.trans (edgeList_length F).le)
    dsimp only [b]
    change 512*ordinaryDivisor*((U.val ∩ W xs).card:ℝ)+U.val.card*(1/(2:ℝ)^64)+8*n*ordinaryDivisor+8*n*t+1 ≤ _
    linarith only [mul_le_mul_of_nonneg_left ww (by positivity : 0≤512*(ordinaryDivisor:ℝ)),size]
  have train := coarseDraw_cost h F hF coarseDenominator
  have coarseE : mean h coarseP (fun xs => ((W xs).card:ℝ)) ≤
      (1/(coarseDenominator:ℝ)+(2*coarseDenominator:ℝ)/2^n)*F.card := by
    cases n with
    | zero => omega
    | succ m => exact coarseDraw_mistakes G h F hF D (2*t) _ (by decide)
  dsimp only
  rw [prog,cost_bind,mean_bind,mean_bind]
  constructor
  · have hc (xs) : cost h (alg xs) ≤ C := by rw [show alg xs = _ from rfl,cost_map]; exact (body xs hw hn).1
    apply (add_le_add_left ((eval_mono h 0 _ _ hc coarseP).trans_eq (mean_const h coarseP C)) (cost h coarseP)).trans_eq
    change cost h (coarseDraw F hF coarseDenominator)+C = _
    rw [train]; simp [sampleSize]
  constructor
  · have hh := eval_mono h 0 _ _ vb coarseP
    change mean h _ _ ≤ mean h _ _ at hh
    rw [mean_scale,mean_add,mean_scale,mean_const] at hh
    have base := Partial.quarter hD hDn hsize
    dsimp only at base
    dsimp only [b,t] at hh
    linarith only [hh,base,mul_le_mul_of_nonneg_left coarseE (by positivity : 0 ≤ 512*(ordinaryDivisor:ℝ))]
  · have he (xs) : mean h (alg xs) (fun z => (mistakes h F z:ℝ)) ≤ E := by
      rw [show alg xs = _ from rfl,mean_map]
      dsimp only [arr]
      simp_rw [finished_errors F (orderPredict xs) D h (2*t)]
      exact (body xs hw hn).2
    exact (eval_mono h 0 _ _ he coarseP).trans_eq (mean_const ..)

def lowCandidate (F : Finset (Edge G)) := ratePredictor F (lowRate (F.card ⌈/⌉ n) (L n)) 2
def lowAllowance (n D : ℕ) := 256*lowErrorFactor*n*((L n) ⌈/⌉ lowScale D (L n))
def lowBudget (n : ℕ) := 64*(128*coarseDenominator^2+lowCostFactor)*n

theorem low_attempt (h : Hidden G) (F : Finset (Edge G)) (hn : 2 ≤ n)
    (active : 2^32*L n ≤ F.card ⌈/⌉ n) (maxD : F.card ⌈/⌉ n ≤ (L n)^2)
    (largeN : (L n)^3 ≤ n) :
    let D := F.card ⌈/⌉ n
    let t := lowAllowance n D
    let alg := validated F (lowCandidate F) (lowBudget n) t
    maxQueries alg ≤ lowBudget n+2240*n ∧
    mean h alg (fun o => if o.isNone then 1 else 0) ≤ 1/2 ∧
    mean h alg (fun o => o.elim 0 fun z => if t < mistakes h F z then 1 else 0) ≤ rare n := by
  let D := F.card ⌈/⌉ n
  let l := L n
  let s := lowScale D l
  let rate := lowRate D l
  let t := lowAllowance n D
  have hn' : 0<n := by omega
  have hl := two_le_L hn
  have hd : L n ≤ D := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^32)).trans active
  obtain ⟨hs,_,_,_,hu,hul,_,_⟩ := low_range (by omega : 0 < L n) hd maxD
  have spos : (0:ℝ)<s := by exact_mod_cast hs
  have hc := density_bounds F hn'
  have hR (j : ℕ) : 0 < rate j ∧ rate j ≤ n := by
    dsimp only [rate,lowRate]
    split
    · exact ⟨by dsimp [l]; omega,hd.trans hc.2.1⟩
    · exact ⟨hu,hul.trans (hd.trans hc.2.1)⟩
  have lift := rate_predictor_bounds h F rate 2 (by decide) hn active (fun j _ => hR j)
    (lowCostFactor*(n:ℝ)) (2*lowErrorFactor*(n:ℝ)*l/s) (by
      intro xs D' a hw hn'
      have arr : Active a := ⟨hn,hc.2.1,(edgeList_length F).le.trans hc.1,active⟩
      obtain ⟨price,err⟩ := low_pairs a h arr hd maxD
      refine ⟨price,(le_div_iff₀ spos).mpr ?_⟩
      simpa only [mul_comm _ (s:ℝ)] using err)
  have cover := (ceilDiv_le_iff_le_mul hs).mp (le_refl (l ⌈/⌉ s))
  have ceilPos : 1 ≤ l ⌈/⌉ s := by
    by_contra! hz
    rw [show l ⌈/⌉ s = 0 by omega,Nat.mul_zero] at cover
    change L n ≤ 0 at cover; omega
  have nt : n ≤ t := by
    dsimp only [t,lowAllowance]
    exact (Nat.le_mul_of_pos_left n (show 0 < 256*lowErrorFactor by decide)).trans
      (Nat.le_mul_of_pos_right _ ceilPos)
  have afford : F.card*L n ≤ n*t := by
    calc
      _ ≤ (n*D)*l := Nat.mul_le_mul_right _ hc.1
      _ ≤ n*(l^2)*l := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ maxD)
      _ = n*l^3 := by ring
      _ ≤ n*t := Nat.mul_le_mul_left n (largeN.trans nt)
  have hF : 0 < F.card := by
    by_contra! hz
    simp [D,Nat.le_zero.mp hz] at hd
    omega
  refine ⟨validated_cap _ _ _ _ (hn'.trans_le nt) afford,?_,validated_sound h F _ _ _ (hn'.trans_le nt)⟩
  · apply validated_progress _ _ _ _ _ (hn'.trans_le nt) hF
    · apply lift.1.trans
      dsimp only [lowBudget]; push_cast; linarith
    · exact lift.2.1.trans (by linarith [Nat.cast_nonneg (α := ℝ) F.card])
    · apply lift.2.2.trans
      apply (div_le_iff₀ spos).mpr
      have cov : (l:ℝ) ≤ (s:ℝ)*(l ⌈/⌉ s:ℕ) := by exact_mod_cast cover
      change _ ≤ ((256*lowErrorFactor*n*(l ⌈/⌉ s):ℕ):ℝ)/128*s
      push_cast
      change _ ≤ (256*lowErrorFactor*(n:ℝ)*(l ⌈/⌉ s:ℕ))/128*s
      nlinarith only [mul_le_mul_of_nonneg_left cov (by positivity : 0 ≤ 2*(lowErrorFactor:ℝ)*n)]

end OptimalSorting.HighProbability
