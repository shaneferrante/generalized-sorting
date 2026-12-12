import OptimalSorting.IdealSorting

namespace OptimalSorting.FairCompiler
open Model FiniteProgram GeneralizedSorting SampleCount
variable {n : ℕ} {G : Graph n} {α β : Type}

/-- Each coin node uses a fresh unbiased bit. -/
noncomputable def fairEval (h : Hidden G) (c : ℝ) (f : α → ℝ) : Program G α → ℝ
  | .done a => f a
  | .ask e k => c+fairEval h c f (k (h.answer e))
  | .coin k => (fairEval h c f (k false)+fairEval h c f (k true))/2

noncomputable def fairCost (h : Hidden G) (p : Program G α) := fairEval h 1 (fun _ => 0) p

def withBits (bits : BitProgram α) (k : α → Program G β) : Program G β :=
  match bits with
  | .ret a => k a
  | .flip next => .coin (fun b => withBits (next (if b then 1 else 0)) k)

theorem withBits_eval (h : Hidden G) (c : ℝ) (f : β → ℝ) [Fintype α] (bits : BitProgram α)
    (k : α → Program G β) :
    fairEval h c f (withBits bits k) = finiteExpect bits.law (fun a => fairEval h c f (k a)) := by
  induction bits with
  | ret => simp [withBits,BitProgram.law,finiteExpect_pure]
  | flip next ih => simp [withBits,fairEval,BitProgram.law,finiteExpect_bind,finiteExpect_uniform,Fin.sum_univ_two,ih]; ring

theorem withBits_exact (h : Hidden G) (tape : ℕ → Bool) (bits : BitProgram α) (k : α → Program G β)
    (P : β → Prop) (hk : ∀ a j, P (run h tape (k a) j).value) (i : ℕ) :
    P (run h tape (withBits bits k) i).value := by
  induction bits generalizing i with
  | ret a => exact hk a i
  | flip next ih => exact ih _ _

/-- The rejection cap increases by one after each uniform choice. The sum
of its conditional error allowances is bounded by a geometric series. -/
def compile (rescue : Program G α) : FiniteProgram G α → ℕ → Program G α
  | .done a, _ => .done a
  | .ask e k, t => .ask e (fun b => compile rescue (k b) t)
  | .draw d _ k, t => withBits (boundedUniformProgram d t) (fun a =>
      match a with
      | none => rescue
      | some x => compile rescue (k x) (t+1))

theorem compile_exact (h : Hidden G) (p : FiniteProgram G α) (rescue : Program G α) (tape : ℕ → Bool)
    (P : α → Prop) (hp : Sure h P p) (hr : ∀ j, P (run h tape rescue j).value) (t i : ℕ) :
    P (run h tape (compile rescue p t) i).value := by
  induction p generalizing i t with
  | done => exact hp
  | ask e k ih => exact ih _ (hp) t i
  | draw d hd k ih =>
    rw [compile]
    apply withBits_exact
    intro x j; cases x with
    | none => exact hr j
    | some x => exact ih x (hp x) _ _

theorem uniform_bound (d t : ℕ) (hd : 0 < d) (R : ℝ) (hR : 0 ≤ R) (f : Fin d → ℝ) (hf : ∀ x, 0 ≤ f x) :
    finiteExpect (boundedUniform d t) (fun a => a.elim R f) ≤ R*(1/2:ℝ)^t + average f := by
  let p := boundedUniform d t
  letI := Fin.pos_iff_nonempty.mp hd
  have he (a : Option (Fin d)) : a.elim R f = R*(if a=none then 1 else 0) + a.elim 0 f := by cases a <;> simp
  simp_rw [he]
  rw [finiteExpect_add,finiteExpect_mul_const,← pmf_point_expectation]
  have hh := option_uniform_subexpect p (boundedUniform_equal_success d t) f hf
  rw [finiteExpect_uniform] at hh
  exact add_le_add (mul_le_mul_of_nonneg_left (boundedUniform_failure d t hd) hR) (hh.trans_eq (by unfold average; ring))

theorem fairCost_nonneg (h : Hidden G) (p : Program G α) : 0 ≤ fairCost h p := by
  induction p with
  | done => exact le_rfl
  | ask e k ih => exact add_nonneg (by norm_num) (ih _)
  | coin k ih => exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

theorem compile_cost (h : Hidden G) (p : FiniteProgram G α) (rescue : Program G α) (R : ℝ)
    (hR : 0 ≤ R) (hr : fairCost h rescue ≤ R) (t : ℕ) :
    fairCost h (compile rescue p t) ≤ cost h p + 2*R*(1/2:ℝ)^t := by
  induction p generalizing t with
  | done => exact le_add_of_nonneg_right (by positivity)
  | ask e k ih =>
    change 1+fairCost h (compile rescue (k (h.answer e)) t) ≤ (1+cost h (k (h.answer e)))+_
    linarith only [ih (h.answer e) t]
  | draw d hd k ih =>
    let f := fun x => fairCost h (compile rescue (k x) (t+1))
    rw [fairCost,compile,withBits_eval,boundedUniformProgram_law]
    have hp (a : Option (Fin d)) : fairEval h 1 (fun _ => (0:ℝ))
        (match a with | none => rescue | some x => compile rescue (k x) (t+1)) ≤ a.elim R f := by
      cases a with
      | none => exact hr
      | some x => exact le_rfl
    apply (finiteExpect_mono _ hp).trans
    apply (uniform_bound d t hd R hR f (fun _ => fairCost_nonneg ..)).trans
    have hh := average_mono _ _ (fun x => ih x (t+1))
    letI := Fin.pos_iff_nonempty.mp hd
    rw [average_add,average_const] at hh
    change average f ≤ _ at hh
    change R*(1/2:ℝ)^t+average f ≤ average (fun x => cost h (k x))+2*R*(1/2:ℝ)^t
    rw [pow_succ] at hh; linarith only [hh]

end OptimalSorting.FairCompiler
