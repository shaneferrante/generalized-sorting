import OptimalSorting.ScheduledPhases

namespace OptimalSorting.Schedule
open Model Finset FiniteProgram Partial Preparation Phases Dense DenseBlock Real
variable {n : ℕ} {G : Graph n}

def stages (F : Finset (Edge G)) : FiniteProgram G (Prediction G) :=
  (densePhase F).bind (fun p => (finishPhase p.pending).map (merge p))

def pendingFactor := sizeFactor + 2*2^32
def phaseQueries := 3*denseQueries + 254*queryConstant
def phaseErrors := 3*leafConstant + 127*stageErrorConstant*(1+sizeFactor)

theorem mean_rpow {α : Type} (h : Hidden G) (p : FiniteProgram G α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : mean h p (fun a => (f a)^s) ≤ (mean h p f)^s := by
  induction p with
  | done => exact le_rfl
  | ask e g ih => simpa only [mean,eval,zero_add] using ih (h.answer e)
  | draw d hd g ih =>
    letI := Fin.pos_iff_nonempty.mp hd
    have hpos (v : Fin d) : 0 ≤ mean h (g v) f := by
      rw [← mean_const h (g v) 0]; exact eval_mono h 0 _ _ hf _
    exact (average_mono _ _ ih).trans (average_rpow _ hpos hs hs')

theorem stages_bounds (h : Hidden G) (F : Finset (Edge G)) (hn : 2 ≤ n) :
    let p := stages F
    mean h p (fun z => (z.pending.card:ℝ)) ≤ pendingFactor*n*L n ∧
    cost h p ≤ phaseQueries*n*L n ∧
    mean h p (fun z => (mistakes h F z:ℝ)) ≤ phaseErrors*n*L n := by
  let front := densePhase F
  let k := finishCount (L n)
  let size := fun z : Prediction G => (z.pending.card:ℝ)
  let err := fun z => (mistakes h F z:ℝ)
  let d := fun z : Prediction G => ((z.pending.card ⌈/⌉ n : ℕ):ℝ)
  let step := fun z : Prediction G => (finishPhase z.pending).map (merge z)
  have hfront := rounds_subset densePredictor (denseThreshold*(L n)^6) F (denseCount (L n))
  change Ensures (fun z => z.pending ⊆ F) front at hfront
  have hL := two_le_L hn
  have hL' : (1:ℝ) ≤ L n := by exact_mod_cast (show 1 ≤ L n by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hs,hc,he⟩ := dense_phase_bounds h F hn
  change mean h front size ≤ _ at hs
  change mean h front err ≤ _ at he
  change cost h front ≤ _ at hc
  have hk : (1+63/log 2:ℝ) ≤ 127 := by
    have hz : (1/2:ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
    have := (div_le_iff₀ (by linarith : 0 < log 2)).mpr (show (63:ℝ) ≤ 126*log 2 by linarith)
    linarith
  have hp (z : Prediction G) := finish_phase_bounds h z.pending hn
  constructor
  · have ht (z : Prediction G) : mean h (step z) size ≤ (1/(4:ℝ)^k)*size z + 4*n*(2^32*L n:ℝ)/3 := by
      rw [show step z = (finishPhase z.pending).map (merge z) by rfl,mean_map]
      have hh (a : Prediction G) : size (merge z a) ≤ size a := by
        change ((a.pending ∩ z.pending).card:ℝ) ≤ a.pending.card; exact_mod_cast card_le_card inter_subset_left
      exact (eval_mono h 0 _ _ hh _).trans ((hp z).1.trans_eq (by dsimp [size,k]; ring))
    have hh := eval_mono h 0 _ _ ht front
    change mean h front _ ≤ mean h front _ at hh; rw [mean_add,mean_scale,mean_const,one_div_mul_eq_div] at hh
    change mean h (front.bind step) size ≤ _
    rw [mean_bind]; apply hh.trans
    have hpower : (L n)^6 ≤ 4^k := (Nat.pow_le_pow_left (Nat.le_add_left (L n) 2) 6).trans (finish_power _)
    have hd : mean h front size/(4:ℝ)^k ≤ sizeFactor*n := (div_le_iff₀ (by positivity)).mpr
      (hs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hpower) (by positivity)))
    have htop := mul_le_mul_of_nonneg_left hL' (by positivity : 0 ≤ (sizeFactor:ℝ)*n)
    unfold pendingFactor; push_cast
    linarith only [hd,htop,show (0:ℝ) ≤ n*L n by positivity]
  constructor
  · have ht (z : Prediction G) : cost h (step z) ≤ (2*queryConstant*(n:ℝ))*((1+63/log 2)*L n) := by
      rw [show step z = (finishPhase z.pending).map (merge z) by rfl,cost_map]; exact (hp z).2.1
    have hh := eval_mono h 0 _ _ ht front
    change mean h front _ ≤ mean h front _ at hh; rw [mean_const] at hh
    change cost h (front.bind step) ≤ _
    rw [cost_bind]; apply (add_le_add hc hh).trans
    have hcoeff := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (L n:ℝ)))
      (by positivity : 0 ≤ 2*queryConstant*(n:ℝ))
    unfold phaseQueries; push_cast; linarith only [hcoeff]
  · have hdm (z : Prediction G) : d z ≤ 1+(1/(n:ℝ))*size z := by
      have hz := (density_bounds z.pending (by omega)).2.2
      have hreal : (n:ℝ)*d z ≤ size z+n := by dsimp [d,size]; exact_mod_cast hz
      rw [one_div_mul_eq_div,← sub_le_iff_le_add' ]; apply (le_div_iff₀ hn').mpr
      linarith only [hreal]
    have hmean := eval_mono h 0 _ _ hdm front
    change mean h front d ≤ mean h front _ at hmean; rw [mean_add,mean_const,mean_scale,one_div_mul_eq_div] at hmean
    have hdensity : mean h front d ≤ (1+sizeFactor:ℝ)*(L n:ℝ)^6 := by
      have hdiv : mean h front size/n ≤ sizeFactor*(L n:ℝ)^6 := (div_le_iff₀ hn').mpr (hs.trans_eq (by ring))
      linarith only [hmean,hdiv,one_le_pow₀ (n := 6) hL']
    let s : ℝ := 1/7
    have hm := mean_rpow h front d (by intro z; dsimp [d]; positivity) (by norm_num : 0 ≤ s) (by norm_num : s ≤ 1)
    have hroot : mean h front (fun z => (d z)^s) ≤ (1+sizeFactor:ℝ)*(L n:ℝ)^(6/7:ℝ) := calc
      _ ≤ (mean h front d)^s := hm
      _ ≤ ((1+sizeFactor:ℝ)*(L n:ℝ)^6)^s := Real.rpow_le_rpow (by
        rw [← mean_const h front 0]; exact eval_mono h 0 _ _ (fun z => by dsimp [d]; positivity) _) hdensity (by norm_num [s])
      _ = (1+sizeFactor:ℝ)^s*(L n:ℝ)^(6/7:ℝ) := by
        rw [mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by positivity)]; norm_num [s]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
        (show (1:ℝ) ≤ 1+sizeFactor by linarith [Nat.cast_nonneg (α := ℝ) sizeFactor]) (show s ≤ 1 by norm_num [s])).trans_eq (Real.rpow_one _)) (by positivity)
    let c := (k:ℝ)*(stageErrorConstant*n)
    have ht (z : Prediction G) (hz : z.pending ⊆ F) : mean h (step z) err ≤ err z + c*(d z)^s := by
      rw [show step z = (finishPhase z.pending).map (merge z) by rfl,mean_map]
      have hpart (a : Prediction G) : err (merge z a) = err z + (mistakes h z.pending a:ℝ) := by
        dsimp only [err]; rw [merge_errors h F z a hz,Nat.cast_add]
      simp_rw [hpart]; rw [mean_add,mean_const]
      exact add_le_add_left ((hp z).2.2.trans_eq (by dsimp only [k,c,d,s]; ring)) _
    have hh := eval_mono_on h 0 _ _ front (ensures_mono _ hfront ht)
    change mean h front _ ≤ mean h front _ at hh; rw [mean_add,mean_scale] at hh
    change mean h (front.bind step) err ≤ _
    rw [mean_bind]; apply hh.trans
    have hf := (finish_total_factor (show 1 ≤ L n by omega) (le_refl (6/7:ℝ))).trans
      (mul_le_mul_of_nonneg_right hk (by positivity))
    have hp' := mul_le_mul_of_nonneg_left hroot (by dsimp [c]; positivity : 0 ≤ c)
    have hbudget := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ stageErrorConstant*(n:ℝ)*(1+sizeFactor))
    dsimp only [phaseErrors,c,k] at *; push_cast
    linarith only [he,hp',hbudget]

end OptimalSorting.Schedule
