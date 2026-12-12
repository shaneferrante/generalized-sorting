import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-! Finite probability identities for the sampler and adaptive algorithms.
All probabilities here are genuine PMFs; real-valued expressions are analysis
only and are not treated as constant-cost executable operations.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

noncomputable def finiteExpect {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a, (p a).toReal * f a

theorem sum_pmf_toReal {α : Type*} [Fintype α] (p : PMF α) :
    (∑ a, (p a).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a)]
  have hs : (∑ a, p a) = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  rw [hs, ENNReal.toReal_one]

theorem finiteExpect_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    finiteExpect p (fun _ => c) = c := by
  simp [finiteExpect, ← sum_mul, sum_pmf_toReal]

theorem finiteExpect_mono {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : finiteExpect p f ≤ finiteExpect p g :=
  sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg)

theorem finiteExpect_nonneg {α : Type*} [Fintype α] (p : PMF α) {f : α → ℝ}
    (h : ∀ a, 0 ≤ f a) : 0 ≤ finiteExpect p f :=
  sum_nonneg (fun a _ => mul_nonneg ENNReal.toReal_nonneg (h a))

theorem finiteExpect_add {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    finiteExpect p (fun a => f a + g a) = finiteExpect p f + finiteExpect p g := by
  simp [finiteExpect, mul_add, sum_add_distrib]

theorem finiteExpect_sub {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    finiteExpect p (fun a => f a - g a) = finiteExpect p f - finiteExpect p g := by
  simp [finiteExpect, mul_sub, sum_sub_distrib]

theorem finiteExpect_mul_const {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) (c : ℝ) :
    finiteExpect p (fun a => c * f a) = c * finiteExpect p f := by
  simp only [finiteExpect, mul_sum]
  apply sum_congr rfl
  intro a ha
  ring

theorem finiteExpect_abs_le {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    |finiteExpect p f| ≤ finiteExpect p (fun a => |f a|) := by
  calc
    _ ≤ ∑ a, |(p a).toReal * f a| := abs_sum_le_sum_abs _ _
    _ = _ := by simp [finiteExpect, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

theorem finiteExpect_pure {α : Type*} [Fintype α] (a : α) (f : α → ℝ) :
    finiteExpect (PMF.pure a) f = f a := by
  classical
  simp [finiteExpect, PMF.pure_apply, apply_ite]

theorem finiteExpect_bind {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    finiteExpect (p.bind q) f = finiteExpect p (fun a => finiteExpect (q a) f) := by
  simp only [finiteExpect, PMF.bind_apply, tsum_fintype]
  simp_rw [ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top _)),
    ENNReal.toReal_mul, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  simp only [mul_sum, mul_assoc]

theorem finiteExpect_map {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → β) (f : β → ℝ) :
    finiteExpect (p.map g) f = finiteExpect p (fun a => f (g a)) := by
  change finiteExpect (p.bind (fun a => PMF.pure (g a))) f = _
  rw [finiteExpect_bind]
  simp_rw [finiteExpect_pure]

noncomputable def eventProbability {α : Type*} [Fintype α] [DecidableEq α] (p : PMF α)
    (A : Finset α) : ℝ := finiteExpect p (fun a => if a ∈ A then 1 else 0)

theorem coupling_expectation_gap {α : Type*} [Fintype α]
    (p q : PMF α) (coupling : PMF (α × α))
    (hleft : coupling.map Prod.fst = p) (hright : coupling.map Prod.snd = q)
    (f : α → ℝ) (d : α → α → ℝ)
    (hlip : ∀ x y, |f x - f y| ≤ d x y) :
    |finiteExpect p f - finiteExpect q f| ≤
      finiteExpect coupling (fun xy => d xy.1 xy.2) := by
  rw [← hleft, ← hright, finiteExpect_map, finiteExpect_map, ← finiteExpect_sub]
  exact (finiteExpect_abs_le coupling _).trans
    (finiteExpect_mono coupling (fun xy => hlip xy.1 xy.2))

/-- Coupling inequality in event-probability form, avoiding an unproved
identification of alternative total-variation definitions. -/
theorem coupling_event_gap {α : Type*} [Fintype α] [DecidableEq α]
    (p q : PMF α) (coupling : PMF (α × α))
    (hleft : coupling.map Prod.fst = p) (hright : coupling.map Prod.snd = q)
    (d : α → α → ℝ) (hzero : ∀ x y, 0 ≤ d x y)
    (hsep : ∀ x y, x ≠ y → 1 ≤ d x y) (A : Finset α) :
    |eventProbability p A - eventProbability q A| ≤
      finiteExpect coupling (fun xy => d xy.1 xy.2) := by
  apply coupling_expectation_gap p q coupling hleft hright _ d
  intro x y
  by_cases heq : x = y
  · subst y
    simpa using hzero x x
  · have hd := hsep x y heq
    split_ifs <;> norm_num <;> linarith [hzero x y]

end GeneralizedSorting
