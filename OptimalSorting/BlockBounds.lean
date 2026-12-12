import OptimalSorting.DenseBlock

namespace OptimalSorting.DenseBlock
open Finset Model FiniteProgram Dense Partial Phases PairParameters RecursiveProgram DenseNode Preparation Real
variable {n : ℕ} {G : Graph n}

/-- Combine the random provisional prediction with the actual two-child
refinement. The upper bound on its mistakes is taken at preparation entry. -/
theorem block_bounds (h : Hidden G) (F : Finset (Edge G)) (cut M r : ℕ)
    (hn : 2 ≤ n) (hr : 0 < r) (hM : Q r ≤ M) (hcut : 512*M ≤ cut) (hl : seedDraws n M ≤ cut)
    (hlog : log (2+(n:ℝ)) ≤ (Q r:ℝ)^2) (hprep : 2^32*L n ≤ cut) (hsqrt : (L n)^2 ≤ cut) :
    let b := B r
    let q := Q r
    let d := F.card ⌈/⌉ n
    let l := seedDraws n M
    let w := b*(stageErrorConstant*n*(d:ℝ)^(1/7:ℝ))
    let alg := block F cut M r
    cost h alg ≤ b*(2*queryConstant*(n:ℝ)) + b*(20*n+(8+2*sparseMaskConstant:ℝ)*(w/M)) ∧
    mean h alg (fun p => (p.pending.card:ℝ)) ≤
      F.card/(4:ℝ)^b+4*(n:ℝ)*cut/3 + F.card/(2*q:ℝ) +
        (2*b:ℝ)*(1024*n*q+n*cut+(1+l:ℝ)*w+1) ∧
    mean h alg (fun p => (mistakes h F p:ℝ)) ≤ leafConstant*(n:ℝ)*b := by
  let b := B r
  let q := Q r
  let prep := prepare F cut b
  let d := F.card ⌈/⌉ n
  let l := seedDraws n M
  let w := b*(stageErrorConstant*n*(d:ℝ)^(1/7:ℝ))
  let W := fun p : Prediction G => (mistakes h F p:ℝ)
  let pending := fun p : Prediction G => (p.pending.card:ℝ)
  let head := 1024*(n:ℝ)*q+n*cut+1
  let U := fun p : Prediction G => F \ p.pending
  let C := (8+2*sparseMaskConstant:ℝ)/(M:ℝ)
  have hp := prepare_cost_errors h F cut b hn hprep hsqrt
  have hw : mean h prep W ≤ w := hp.2
  have hv := prepare_pending h F cut b hn hprep
  have hlocal (p : Prediction G) := refine_bounds h p.direction (U p) cut M r hn hr hM hcut hl hlog
  have hM' : 0 < M := (Nat.two_pow_pos _).trans_le hM
  have hC : 0 ≤ C := by dsimp [C]; positivity
  constructor
  · have hh (p : Prediction G) : cost h (commit F cut M r p) ≤ b*(20*n+C*W p) := by
      rw [commit,cost_map]; apply (hlocal p).1.trans
      change ((b:ℝ)-1)*(20*n+(8+2*sparseMaskConstant:ℝ)*(W p/M)) ≤ _
      rw [show (8+2*sparseMaskConstant:ℝ)*(W p/M) = C*W p by dsimp [C]; ring]
      apply mul_le_mul_of_nonneg_right (by linarith)
      dsimp [W]; positivity
    have h := eval_mono h 0 _ _ hh prep
    change mean _ prep _ ≤ mean _ prep _ at h
    rw [mean_scale,mean_add,mean_const,mean_scale] at h
    rw [block,cost_bind]
    apply (add_le_add hp.1 h).trans
    apply add_le_add_left; apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add_left
    exact (mul_le_mul_of_nonneg_left hw hC).trans_eq (by dsimp [C,w]; ring)
  constructor
  · have hyp (p : Prediction G) : mean h (commit F cut M r p) pending ≤
        pending p + F.card/(2*q:ℝ) + (2*b:ℝ)*(head+(1+l:ℝ)*W p) := by
      rw [commit,mean_map]
      have hpt (Y : Finset (Edge G)) : pending ⟨(p.pending ∩ F) ∪ Y,p.direction⟩ ≤ pending p + Y.card := by
        dsimp only [pending]; exact_mod_cast (card_union_le ..).trans (Nat.add_le_add_right (card_le_card (inter_subset_left : p.pending ∩ F ⊆ p.pending)) _)
      have hh := eval_mono h 0 _ _ hpt (refine p.direction cut M r (U p))
      change mean h _ _ ≤ mean h _ _ at hh
      rw [mean_add,mean_const] at hh
      have hr' := (hlocal p).2.1
      have hsz : ((U p).card:ℝ)/(2*q:ℝ) ≤ F.card/(2*q:ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (sdiff_subset : U p ⊆ F)) (by positivity)
      have hz : 0 ≤ head+(1+l:ℝ)*W p := by dsimp [head,W]; positivity
      change _ ≤ ((U p).card:ℝ)/(2*q:ℝ)+(2*b-1:ℝ)*(1024*n*q+n*cut+(1+l:ℝ)*W p+1) at hr'
      rw [show 1024*n*q+n*cut+(1+l:ℝ)*W p+1 = head+(1+l:ℝ)*W p by dsimp [head]; ring] at hr'
      linarith only [hh,hr',hsz,hz]
    have hh := eval_mono h 0 _ _ hyp prep
    change mean h prep _ ≤ mean h prep _ at hh
    rw [mean_add,mean_add,mean_const,mean_scale,mean_add,mean_const,mean_scale] at hh
    rw [block,mean_bind]
    apply hh.trans
    have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 1+(l:ℝ))) (by positivity : 0 ≤ 2*(b:ℝ))
    change mean h prep pending ≤ _ at hv
    change _ ≤ (F.card/(4:ℝ)^b+4*(n:ℝ)*cut/3) + F.card/(2*q:ℝ)+(2*b:ℝ)*(1024*n*q+n*cut+(1+l:ℝ)*w+1)
    dsimp only [head]; linarith only [he,hv]
  · have he (p : Prediction G) : mean h (commit F cut M r p) (fun z => (mistakes h F z:ℝ)) ≤ leafConstant*(n:ℝ)*b := by
      rw [commit,mean_map]
      have hset (Y : Finset (Edge G)) : F \ ((p.pending ∩ F) ∪ Y) = U p \ Y := by
        ext e; simp only [U,mem_sdiff,mem_inter,mem_union]; tauto
      simpa only [mistakes,hset,wrong,U] using (hlocal p).2.2
    rw [block,mean_bind]
    exact (eval_mono h 0 _ _ he prep).trans_eq (mean_const ..)

end OptimalSorting.DenseBlock
