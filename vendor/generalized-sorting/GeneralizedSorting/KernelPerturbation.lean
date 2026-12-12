import GeneralizedSorting.CouplingContraction
import GeneralizedSorting.RejectionError

/-! Finite-horizon error accumulation for approximate transition kernels.
The one-step premise controls every [0,1]-valued test, not just point masses.
-/

namespace GeneralizedSorting

theorem kernelWalk_succ_first {α : Type*} (K : α → PMF α) (t : ℕ) (x : α) :
    kernelWalk K (t + 1) x = (K x).bind (kernelWalk K t) := by
  induction t with
  | zero => simp [kernelWalk, PMF.pure_bind, PMF.bind_pure]
  | succ t ih =>
    change (kernelWalk K (t + 1) x).bind K = _
    rw [ih, PMF.bind_bind]
    rfl

theorem finiteExpect_abs_difference_le {α : Type*} [Fintype α] (p : PMF α)
    (f g : α → ℝ) (D : ℝ) (h : ∀ a, |f a - g a| ≤ D) :
    |finiteExpect p f - finiteExpect p g| ≤ D := by
  rw [← finiteExpect_sub]
  exact (finiteExpect_abs_le p _).trans
    ((finiteExpect_mono p h).trans_eq (finiteExpect_const p D))

theorem kernelWalk_perturbation {α : Type*} [Fintype α] (K L : α → PMF α) (δ : ℝ)
    (hstep : ∀ x f, (∀ a, 0 ≤ f a ∧ f a ≤ 1) →
      |finiteExpect (K x) f - finiteExpect (L x) f| ≤ δ)
    (t : ℕ) (x : α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    |finiteExpect (kernelWalk K t x) f - finiteExpect (kernelWalk L t x) f| ≤ (t : ℝ) * δ := by
  induction t generalizing x with
  | zero => simp [kernelWalk, finiteExpect_pure]
  | succ t ih =>
    rw [kernelWalk_succ_first, kernelWalk_succ_first, finiteExpect_bind, finiteExpect_bind]
    have hinner := finiteExpect_abs_difference_le (K x)
      (fun y => finiteExpect (kernelWalk K t y) f)
      (fun y => finiteExpect (kernelWalk L t y) f) ((t : ℝ) * δ) (fun y => ih y)
    have houter := hstep x (fun y => finiteExpect (kernelWalk L t y) f)
      (fun y => finiteExpect_unit_bounds (kernelWalk L t y) f hf)
    have htri := abs_sub_le
      (finiteExpect (K x) (fun y => finiteExpect (kernelWalk K t y) f))
      (finiteExpect (K x) (fun y => finiteExpect (kernelWalk L t y) f))
      (finiteExpect (L x) (fun y => finiteExpect (kernelWalk L t y) f))
    rw [Nat.cast_add_one]
    linarith

end GeneralizedSorting
