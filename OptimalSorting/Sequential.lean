import OptimalSorting.FiniteProgram
import OptimalSorting.PairRisk

namespace OptimalSorting.FiniteProgram
open Model Finset Incidences.Array
variable {n : ℕ} {G : Graph n} {α β : Type}

noncomputable def mean (h : Hidden G) (p : FiniteProgram G α) (f : α → ℝ) := eval h 0 f p
noncomputable def cost (h : Hidden G) (p : FiniteProgram G α) := eval h 1 (fun _ => 0) p

theorem mean_const (h : Hidden G) (p : FiniteProgram G α) (x : ℝ) : mean h p (fun _ => x) = x := eval_const h x p

theorem mean_add (h : Hidden G) (p : FiniteProgram G α) (f g : α → ℝ) :
    mean h p (fun x => f x+g x) = mean h p f + mean h p g := by simpa [mean] using eval_add h 0 0 f g p

theorem mean_scale (h : Hidden G) (p : FiniteProgram G α) (b : ℝ) (f : α → ℝ) :
    mean h p (fun x => b*f x) = b*mean h p f := by simpa [mean] using eval_scale h b 0 f p

theorem mean_bind (h : Hidden G) (p : FiniteProgram G α) (g : α → FiniteProgram G β) (f : β → ℝ) :
    mean h (p.bind g) f = mean h p (fun x => mean h (g x) f) := eval_bind .. 

theorem cost_bind (h : Hidden G) (p : FiniteProgram G α) (g : α → FiniteProgram G β) :
    cost h (p.bind g) = cost h p + mean h p (fun x => cost h (g x)) := by
  rw [cost,eval_bind]
  simpa only [add_zero,zero_add,mean,cost] using eval_add h 1 0 (fun _ => 0) (fun x => cost h (g x)) p

theorem mean_map (h : Hidden G) (p : FiniteProgram G α) (g : α → β) (f : β → ℝ) :
    mean h (p.map g) f = mean h p (fun x => f (g x)) := mean_bind ..

theorem cost_map (h : Hidden G) (p : FiniteProgram G α) (g : α → β) : cost h (p.map g) = cost h p := by
  rw [map,cost_bind]; change _ + mean h p (fun _ => 0) = _; rw [mean_const,add_zero]

theorem mean_log (h : Hidden G) (p : FiniteProgram G α) (X : α → ℝ) (hX : ∀ x, 0 < X x)
    (v : ℝ) (hv : 0 < v) (hm : mean h p X ≤ v) : mean h p (fun x => Real.log (X x)) ≤ Real.log v := by
  have point (x : α) : Real.log (X x) ≤ (Real.log v-1)+(1/v)*X x := by
    have ht := Real.log_le_sub_one_of_pos (div_pos (hX x) hv)
    rw [Real.log_div (hX x).ne' hv.ne'] at ht
    linarith [show (1/v)*X x = X x/v by ring]
  have hh := eval_mono h 0 _ _ point p
  change mean h p _ ≤ mean h p _ at hh
  rw [mean_add,mean_const,mean_scale] at hh
  have hp := mul_le_mul_of_nonneg_left hm (show 0 ≤ 1/v by positivity)
  rw [one_div_mul_cancel hv.ne'] at hp
  linarith

abbrev Restricted (R : Finset ℕ) := {U : Finset ℕ // U ⊆ R}
abbrev Stage (G : Graph n) (R : Finset ℕ) := ℕ → Restricted R → FiniteProgram G (Option (Finset ℕ))

def restrictOutput {R : Finset ℕ} (U : Restricted R) (x : Option (Finset ℕ)) : Option (Restricted R) :=
  x.map (fun V => ⟨V ∩ U.val,inter_subset_right.trans U.property⟩)

def advance {R : Finset ℕ} (step : Stage G R) (j : ℕ) : Option (Restricted R) → FiniteProgram G (Option (Restricted R))
  | none => .done none
  | some U => (step j U).map (restrictOutput U)

def runStages (R : Finset ℕ) (step : Stage G R) : ℕ → FiniteProgram G (Option (Restricted R))
  | 0 => .done (some ⟨R,Subset.refl _⟩)
  | j+1 => (runStages R step j).bind (advance step j)

def errors (W : Finset ℕ) {R : Finset ℕ} (v : Option (Restricted R)) : ℝ := loss W (v.map Subtype.val)

theorem errors_restrict {R : Finset ℕ} (W : Finset ℕ) (U : Restricted R) (v : Option (Finset ℕ)) :
    errors W (restrictOutput U v) = loss (U.val ∩ W) v := by
  cases v with
  | none => rfl
  | some V =>
    change ((W ∩ (V ∩ U.val)).card:ℝ) = ((U.val ∩ W ∩ V).card:ℝ)
    rw [inter_left_comm W V,inter_comm W U.val,inter_comm V,inter_assoc]

/-- Query increment at a reached pair, averaged over its actual input. -/
theorem prefix_queries (h : Hidden G) (R W : Finset ℕ) (step : Stage G R) (j : ℕ)
    (b c : ℝ) (hb : 0 ≤ b) (hs : ∀ U, cost h (step j U) ≤ b+c*(W ∩ U.val).card) :
    cost h (runStages R step (j+1)) ≤ cost h (runStages R step j) + b + c*mean h (runStages R step j) (errors W) := by
  let p := runStages R step j
  have hp (x : Option (Restricted R)) : cost h (advance step j x) ≤ b+c*errors W x := by
    cases x with
    | none => simpa only [advance,cost,eval,errors,Option.map_none,loss,mul_zero,add_zero] using hb
    | some U => simpa only [advance,cost_map,errors,Option.map_some,loss] using hs U
  have hh := eval_mono h 0 _ _ hp p
  change mean h p _ ≤ mean h p _ at hh
  rw [mean_add,mean_const,mean_scale] at hh
  rw [runStages,cost_bind,add_assoc]; exact add_le_add_left hh _

/-- Jensen at the distribution of the runStages, including an earlier failed
branch with no remaining commitments. -/
theorem prefix_errors (h : Hidden G) (R W : Finset ℕ) (step : Stage G R) (j : ℕ)
    (b c d v : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hmean : mean h (runStages R step j) (errors W) ≤ v)
    (hs : ∀ U, mean h (step j U) (loss (U.val ∩ W)) ≤ b+c*Real.log (2+d*(W ∩ U.val).card)) :
    mean h (runStages R step (j+1)) (errors W) ≤ b+c*Real.log (2+d*v) := by
  let p := runStages R step j
  let X := fun x : Option (Restricted R) => 2+d*errors W x
  have he (x : Option (Restricted R)) : 0 ≤ errors W x := by cases x <;> simp [errors,loss]
  have hx (x) : 0 < X x := by dsimp [X]; linarith [mul_nonneg hd (he x)]
  have hm : mean h p X ≤ 2+d*v := by unfold X; rw [mean_add,mean_const,mean_scale]; gcongr
  have hj := mean_log h p X hx _ (by linarith [mul_nonneg hd hv]) hm
  have hpoint (x) : mean h (advance step j x) (errors W) ≤ b+c*Real.log (X x) := by
    cases x with
    | none =>
      change (0:ℝ) ≤ b+c*Real.log (2+d*0); simp only [mul_zero,add_zero]
      exact add_nonneg hb (mul_nonneg hc (Real.log_nonneg (by norm_num)))
    | some U =>
      rw [advance,mean_map]
      simp_rw [errors_restrict]; exact hs U
  have hh := eval_mono h 0 _ _ hpoint p
  change mean h p _ ≤ mean h p _ at hh
  rw [mean_add,mean_const,mean_scale] at hh
  rw [runStages,mean_bind]
  exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left hj hc) _)

end OptimalSorting.FiniteProgram
