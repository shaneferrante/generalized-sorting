import OptimalSorting.PartialCost

namespace OptimalSorting.Partial
open Finset Model Incidences Incidences.Array FiniteProgram PairParameters Phases Real SampleCount Coarse
variable {n : ℕ} {G : Graph n}

def coarseDenominator : ℕ := 2^40
def queryConstant : ℕ := 128*coarseDenominator^2 + 3*stageQueryConstant

theorem edge_count (F : Finset (Edge G)) : F.card ≤ n^2 := calc
  _ = (F.image Subtype.val).card := (card_image_of_injective _ Subtype.val_injective).symm
  _ ≤ Fintype.card (Arc n) := card_le_univ _
  _ = _ := by simp [Arc,pow_two]

theorem density_bounds (F : Finset (Edge G)) (hn : 0 < n) :
    let D := F.card ⌈/⌉ n
    F.card ≤ n*D ∧ D ≤ n ∧ n*D ≤ F.card+n := by
  let D := F.card ⌈/⌉ n
  have hh := (ceilDiv_le_iff_le_mul hn).mp (le_refl D)
  refine ⟨hh,(ceilDiv_le_iff_le_mul hn).mpr (by simpa [pow_two] using edge_count F),?_⟩
  rw [Nat.ceilDiv_eq_add_pred_div,Nat.mul_comm]
  exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

theorem quarter {n f D : ℕ} (hd : 2^32 ≤ D) (hn : D ≤ n) (hf : n*D ≤ 2*f) :
    let t := D/ordinaryDivisor
    3*(512*ordinaryDivisor*((1/(coarseDenominator:ℝ)+(2*coarseDenominator:ℝ)/2^n)*f) +
      f*(1/(2:ℝ)^64) + 8*n*ordinaryDivisor + 8*n*t + 1) ≤ (f:ℝ)/4 := by
  let t := D/ordinaryDivisor
  have hn' : 81 ≤ n := by omega
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn'
  have htail : (2*coarseDenominator:ℝ)/2^n ≤ 1/coarseDenominator :=
    (div_le_div_iff₀ (by positivity) (by exact_mod_cast (by decide : 0 < coarseDenominator))).mpr (by
      norm_num [coarseDenominator] at hp ⊢; linarith)
  have hco := mul_le_mul_of_nonneg_right (add_le_add_left htail (1/(coarseDenominator:ℝ))) (by positivity : 0 ≤ (f:ℝ))
  have hd' : (4294967296:ℝ) ≤ D := by exact_mod_cast hd
  have hf' : (n:ℝ)*D ≤ 2*f := by exact_mod_cast hf
  have hlarge := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ (n:ℝ))
  have ht : ordinaryDivisor*t ≤ D := Nat.mul_div_le .. 
  have hraw := Nat.mul_le_mul_left n ht
  have hraw' : (n:ℝ)*(65536*t) ≤ n*D := by exact_mod_cast hraw
  have hn'' : (81:ℝ) ≤ n := by exact_mod_cast hn'
  change 3*(512*ordinaryDivisor*((1/(coarseDenominator:ℝ)+(2*coarseDenominator:ℝ)/2^n)*f) +
      f*(1/(2:ℝ)^64) + 8*n*ordinaryDivisor + 8*n*t + 1) ≤ (f:ℝ)/4
  norm_num [coarseDenominator,ordinaryDivisor] at hco ⊢
  linarith only [hco,hlarge,hf',hraw',hn'']

structure Guarantees (h : Hidden G) (F : Finset (Edge G)) (D : ℕ) (p : FiniteProgram G (Prediction G)) : Prop where
  deferred_quarter : mean h p (fun r => (r.pending.card:ℝ)) ≤ F.card/4
  committed_errors : mean h p (fun r => (mistakes h F r:ℝ)) ≤ stageErrorConstant*n*(D:ℝ)^(1/7:ℝ)
  queries : cost h p ≤ queryConstant*n*(1+L n/sqrt D)

/-- Lemma 1 for a concrete public comparison program. The constants, sample
sizes, cut-off and all three reciprocal rates are specified integers. -/
theorem partial_predictor (h : Hidden G) (F : Finset (Edge G)) (hn2 : 2 ≤ n)
    (large : 2^32*L n ≤ F.card ⌈/⌉ n) :
    Guarantees h F (F.card ⌈/⌉ n) (predictor F coarseDenominator) := by
  let D := F.card ⌈/⌉ n
  let t := D/ordinaryDivisor
  have hn : 0 < n := by omega
  obtain ⟨hslots,hDn,hf'⟩ := density_bounds F hn
  have hL := two_le_L hn2
  have hD : 2^32 ≤ D := by dsimp [D]; omega
  have hw : 0 < D := by omega
  have hsize : n*D ≤ 2*F.card := by
    have h2 := Nat.mul_le_mul_left n (show 2 ≤ D by omega)
    change n*D ≤ F.card+n at hf'; omega
  have hF : F.Nonempty := card_pos.mp (by have := Nat.mul_pos hn hw; omega)
  let r := coarseDenominator
  let coarseP := coarseDraw F hF r
  let alg := fromCoarse F D hw hn
  let arr := fun xs => predictArray F (orderPredict xs) D
  let W := fun xs => initialBad (arr xs) h
  have ha (xs) : Active (arr xs) := ⟨hn2,hDn,(edgeList_length F).le.trans hslots,large⟩
  have hprog : predictor F r = coarseP.bind alg := by
    have hw' : 0 < F.card ⌈/⌉ n := hw
    simp only [predictor,dif_pos hF,dif_pos hn,dif_pos hw']; rfl
  change Guarantees h F D (predictor F r)
  rw [hprog]
  constructor
  · let b := F.card*(1/(2:ℝ)^64) + 8*n*ordinaryDivisor + 8*n*t + 1
    have hstage (xs) : mean h (alg xs) (fun z => (z.pending.card:ℝ)) ≤ 3*(512*ordinaryDivisor*((W xs).card:ℝ)+b) := by
      unfold alg fromCoarse; rw [mean_map]
      simp_rw [finished_volume]
      have hh := stages_held_bound (arr xs) h (ha xs) 3
      change _ ≤ (3:ℝ)*(512*ordinaryDivisor*((W xs).card:ℝ) + (edgeList F).length*(1/(2:ℝ)^64) +
          8*n*ordinaryDivisor + 8*n*t + 1) at hh
      rw [edgeList_length] at hh
      exact hh.trans_eq (by dsimp [b]; ring)
    have hmean : mean h coarseP (fun xs => ((W xs).card:ℝ)) ≤ (1/(r:ℝ)+(2*r:ℝ)/2^n)*F.card := by
      cases n with
      | zero => omega
      | succ m => exact coarseDraw_mistakes G h F hF D (2*t) r (by decide)
    have hh := eval_mono h 0 _ _ hstage coarseP
    change mean h coarseP _ ≤ mean h coarseP _ at hh
    rw [mean_scale,mean_add,mean_scale,mean_const] at hh
    rw [mean_bind]
    apply hh.trans
    apply le_trans (b := 3*(512*ordinaryDivisor*((1/(r:ℝ)+(2*r:ℝ)/2^n)*F.card)+b))
    · gcongr
    · convert quarter hD hDn hsize using 1; dsimp [b,t,r]; ring
  · have hstage (xs) : mean h (alg xs) (fun z => (mistakes h F z:ℝ)) ≤ stageErrorConstant*n*(D:ℝ)^(1/7:ℝ) := by
      unfold alg fromCoarse; rw [mean_map]
      simp_rw [finished_errors F (orderPredict xs) D h (2*t)]
      have hh := stages_errors (arr xs) h (ha xs) 2
      convert hh using 1; norm_num [rateExponent,arr,predictArray]
    rw [mean_bind]
    exact (eval_mono h 0 _ _ hstage coarseP).trans_eq (mean_const ..)
  · let z := L n / sqrt (D:ℝ)
    have hstage (xs) : cost h (alg xs) ≤ 3*(stageQueryConstant*(n:ℝ)*(1+z)) := by
      unfold alg fromCoarse; rw [cost_map]
      exact stages_cost (arr xs) h (ha xs) 3 (by decide)
    have hmean := (eval_mono h 0 _ _ hstage coarseP).trans_eq (mean_const ..)
    rw [cost_bind,coarseDraw_cost]
    apply (add_le_add_left hmean _).trans
    change ((sampleSize r n:ℕ):ℝ) + 3*(stageQueryConstant*(n:ℝ)*(1+z)) ≤ queryConstant*n*(1+z)
    dsimp only [sampleSize,r,queryConstant]; push_cast
    have hz : 0 ≤ z := by unfold z; positivity
    nlinarith only [mul_nonneg (by positivity : 0 ≤ (128:ℝ)*coarseDenominator^2*n) hz]

end OptimalSorting.Partial
