import OptimalSorting.DenseTheorem
import OptimalSorting.HighProbabilityNode

/-! A preliminary call for the dense chain. Train with the ordinary predictor
and apply one seeded filter to its proposed commitments. This uses the
December 2 comparison subroutines already implemented in the library. -/
namespace OptimalSorting.HighProbability
open Model FiniteProgram Finset Partial Phases DenseBlock DenseNode PairParameters Real
variable {n : ℕ} {G : Graph n}

def preliminary (F : Finset (Edge G)) : FiniteProgram G (Prediction G) :=
  let x := unitScale (F.card ⌈/⌉ n)
  (predictor F coarseDenominator).bind fun p =>
    (nodeFilter p.direction (cutFactor*x^21) 4 (x^7) (F \ p.pending)).map fun J =>
      ⟨(p.pending ∩ F) ∪ (J ∩ F), p.direction⟩

theorem preliminary_subset (F : Finset (Edge G)) :
    Ensures (fun p => p.pending ⊆ F) (preliminary F) := by
  apply (ensures_bind ..).mpr
  apply ensures_of_all
  intro p
  apply (ensures_bind ..).mpr
  apply ensures_of_all
  exact fun _ => union_subset inter_subset_right inter_subset_right

theorem preliminary_bounds (h : Hidden G) (F : Finset (Edge G)) (hn : 2 ≤ n)
    (active : denseThreshold*(L n)^6 ≤ F.card ⌈/⌉ n) :
    let p := preliminary F
    cost h p ≤ denseQueries*n ∧
    mean h p (fun z => (z.pending.card:ℝ)) ≤ (F.card:ℝ)*3/8 ∧
    mean h p (fun z => (mistakes h F z:ℝ)) ≤ 720001*(n:ℝ)*L n := by
  let d := F.card ⌈/⌉ n
  let x := unitScale d
  let M := x^7
  let cut := cutFactor*x^21
  let l := seedDraws n M
  let W := provisionalFactor*n*M
  let train := predictor F coarseDenominator
  let U := fun p : Prediction G => F \ p.pending
  let w := fun p : Prediction G => (mistakes h F p:ℝ)
  let node := fun p : Prediction G => nodeFilter p.direction cut 4 M (U p)
  let merge := fun (p : Prediction G) (J : Finset (Edge G)) =>
    (⟨(p.pending ∩ F) ∪ (J ∩ F),p.direction⟩ : Prediction G)
  have prog : preliminary F = train.bind (fun p => (node p).map (merge p)) := rfl
  obtain ⟨_,hdn,hfd⟩ := density_bounds F (by omega)
  obtain ⟨hmin,hlM,_,hfour,hqM,_,_⟩ := dense_parameters hn hdn active
  have hx : 1 ≤ x := (by decide : 1 ≤ minScale).trans hmin
  obtain ⟨hcut,hseed,_,_⟩ := cutoff_bounds hx hlM
  have hM : 4 ≤ M := hfour.trans hqM
  have hL := two_le_L hn
  have hd2 : 2 ≤ d := (show 2 ≤ denseThreshold by decide).trans
    ((Nat.le_mul_of_pos_right _ (pow_pos (show 0 < L n by omega) 6)).trans active)
  obtain ⟨hdu,hud⟩ := unit_bounds (show 0 < d by omega)
  have hactive : 2^32*L n ≤ d := (Nat.mul_le_mul (by decide : 2^32 ≤ denseThreshold)
    (Nat.le_pow (by decide : 0 < 6))).trans active
  have hsquare : (L n)^2 ≤ d := (Nat.pow_le_pow_right (by omega : 0 < L n) (by decide : 2 ≤ 6)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < denseThreshold)).trans active)
  change n*d ≤ F.card+n at hfd
  have sumSize : n*d ≤ 2*F.card := by
    have z : 2*n ≤ n*d := (Nat.mul_comm 2 n).le.trans (Nat.mul_le_mul_left n hd2)
    omega
  have hs := volume_slack (n := n) (b := 1) (q := 4) (l := l) (by omega : 1 ≤ n) hmin hM (show 1 ≤ 7*x by omega) hseed hud
  have slack : 32*(1024*n*4+n*cut+(1+l)*W+1) ≤ 2*F.card := by
    change 32*(2*n*cut + 2*1*(1024*n*4+n*cut+(1+l)*W+1)) ≤ n*d at hs
    omega
  have g := partial_predictor h F hn hactive
  have trainCost : cost h train ≤ 2*queryConstant*(n:ℝ) := by
    have sqrtBound := Real.sqrt_le_sqrt (show (L n:ℝ)^2 ≤ (d:ℝ) by exact_mod_cast hsquare)
    rw [Real.sqrt_sq (by positivity)] at sqrtBound
    have div := (div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega)))).mpr sqrtBound
    apply g.queries.trans
    change queryConstant*n*(1+(L n:ℝ)/sqrt d) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left div (by positivity : (0:ℝ) ≤ queryConstant*n)]
  have trainErrors : mean h train w ≤ W := by
    apply g.committed_errors.trans
    have hdR : (d:ℝ)^(1/7:ℝ) ≤ (x:ℝ)^6 := calc
      _ ≤ ((x:ℝ)^42)^(1/7:ℝ) := rpow_le_rpow (by positivity) (by exact_mod_cast hdu) (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (x:ℝ))]; norm_num
    have xm : x^6 ≤ M := Nat.pow_le_pow_right hx (by decide : 6 ≤ 7)
    calc
      _ ≤ stageErrorConstant*n*(M:ℝ) := mul_le_mul_of_nonneg_left (hdR.trans (by exact_mod_cast xm)) (by positivity)
      _ ≤ _ := by dsimp only [W,provisionalFactor]; push_cast; nlinarith only [show 0 ≤ (stageErrorConstant:ℝ)*n*M by positivity]
  have localBounds (p : Prediction G) := node_bounds h p.direction (U p) cut 4 M hn (by decide) hM hcut hseed
  let C : ℝ := (8+2*sparseMaskConstant)/M
  have cpos : 0 ≤ C := by dsimp [C]; positivity
  have nodeCost (p : Prediction G) : cost h (node p) ≤ 20*n+C*w p := by
    apply (localBounds p).1.trans_eq
    change 20*n+(8+2*sparseMaskConstant:ℝ)*(w p/M) = _
    dsimp only [C]; ring
  have vol (p : Prediction G) :
      mean h ((node p).map (merge p)) (fun z => (z.pending.card:ℝ)) ≤
        (p.pending.card:ℝ)+(F.card:ℝ)/16+(1024*n*4+n*cut+1)+(1+l:ℝ)*w p := by
    rw [mean_map]
    have sizes (J : Finset (Edge G)) : ((merge p J).pending.card:ℝ) ≤ (p.pending.card:ℝ)+J.card := by
      exact_mod_cast (card_union_le ..).trans (Nat.add_le_add (card_le_card (inter_subset_left : p.pending ∩ F ⊆ _))
        (card_le_card (inter_subset_left : J ∩ F ⊆ _)))
    have hh := eval_mono h 0 _ _ sizes (node p)
    change mean h _ _ ≤ mean h _ _ at hh
    rw [mean_add,mean_const] at hh
    have localVol := (localBounds p).2.1
    change mean h (node p) (fun J => (J.card:ℝ)) ≤ ((U p).card:ℝ)/(4*4)+
      (1024*n*4+n*cut+(1+l:ℝ)*w p+1) at localVol
    have subset : ((U p).card:ℝ) ≤ F.card := by exact_mod_cast card_le_card (sdiff_subset : F \ p.pending ⊆ F)
    linarith only [hh,localVol,subset]
  have logCap : log (2+(n:ℝ)) ≤ L n := by
    have pow : 2+(n:ℝ) ≤ (2:ℝ)^(L n) := by exact_mod_cast (by
      have := Nat.le_pow_clog (by decide : 1<2) (n+2)
      change n+2 ≤ 2^(L n) at this; omega : 2+n ≤ 2^(L n))
    have hh := log_le_log (by positivity) pow
    rw [Real.log_pow] at hh
    exact hh.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9]))
  have err (p : Prediction G) : mean h ((node p).map (merge p)) (fun z => (mistakes h F z:ℝ)) ≤
      720001*(n:ℝ)*L n := by
    rw [mean_map]
    have eq (J : Finset (Edge G)) : mistakes h F (merge p J) = (wrong h p.direction (U p \ J)).card := by
      have setEq : F \ ((merge p J).pending) = U p \ J := by ext e; simp only [merge,U,mem_sdiff,mem_inter,mem_union]; tauto
      simp only [mistakes,setEq,merge,wrong]
    simp_rw [eq]
    apply (localBounds p).2.2.trans
    have count := (card_le_card (filter_subset .. : wrong h p.direction (U p) ⊆ U p)).trans (edge_count _)
    have div : ((wrong h p.direction (U p)).card:ℝ)/((n:ℝ)*4) ≤ n := (div_le_iff₀ (by positivity)).mpr (by
      have v : ((wrong h p.direction (U p)).card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast count
      nlinarith only [v,sq_nonneg (n:ℝ)])
    have log := (log_le_log (by positivity : 0 < 2+((wrong h p.direction (U p)).card:ℝ)/((n:ℝ)*4)) (add_le_add_left div 2)).trans logCap
    have nl : 1 ≤ n*L n := Nat.mul_pos (by omega) (by omega)
    have nlR : (1:ℝ) ≤ n*L n := by exact_mod_cast nl
    nlinarith only [mul_le_mul_of_nonneg_left log (by positivity : 0 ≤ 180000*(n:ℝ)*4),nlR]
  dsimp only
  rw [prog,cost_bind,mean_bind,mean_bind]
  constructor
  · simp_rw [cost_map]
    have hh := eval_mono h 0 _ _ nodeCost train
    change mean h _ _ ≤ mean h _ _ at hh
    rw [mean_add,mean_const,mean_scale] at hh
    have scale : C*(W:ℝ) = (8+2*sparseMaskConstant:ℝ)*(provisionalFactor*n) := by
      dsimp only [C,W]; push_cast
      field_simp [show (M:ℝ) ≠ 0 by exact_mod_cast (show M ≠ 0 by omega)]
    unfold denseQueries; push_cast
    nlinarith only [trainCost,hh,(mul_le_mul_of_nonneg_left trainErrors cpos).trans_eq scale]
  constructor
  · have hh := eval_mono h 0 _ _ vol train
    change mean h _ _ ≤ mean h _ _ at hh
    rw [mean_add,mean_add,mean_add,mean_const,mean_const,mean_scale] at hh
    have vv : (32:ℝ)*(1024*n*4+n*cut+(1+l:ℝ)*W+1) ≤ 2*F.card := by exact_mod_cast slack
    have trainVol : mean h train (fun p => (p.pending.card:ℝ)) ≤ F.card/4 := g.deferred_quarter
    linarith only [hh,vv,trainVol,mul_le_mul_of_nonneg_left trainErrors (by positivity : 0 ≤ 1+(l:ℝ))]
  · exact (eval_mono h 0 _ _ err train).trans_eq (mean_const ..)

end OptimalSorting.HighProbability
