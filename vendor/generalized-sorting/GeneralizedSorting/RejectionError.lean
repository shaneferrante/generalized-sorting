import GeneralizedSorting.BoundedRejection

/-! Replacing bounded-rejection failure by a fixed output perturbs every event
by at most the failure probability. Successful outputs have exact uniform law.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

theorem option_equal_success_mass {α : Type*} [Fintype α] [Nonempty α]
    (p : PMF (Option α)) (heq : ∀ a b, p (some a) = p (some b)) (a : α) :
    (p (some a)).toReal = (1 - (p none).toReal) / Fintype.card α := by
  have hs := sum_pmf_toReal p
  rw [Fintype.sum_option] at hs
  have he : ∀ b, (p (some b)).toReal = (p (some a)).toReal :=
    fun b => congrArg ENNReal.toReal (heq b a)
  simp_rw [he] at hs
  simp only [sum_const, card_univ, nsmul_eq_mul] at hs
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (eq_div_iff hc).mpr
  linarith

theorem eventProbability_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) (A : Finset α) : 0 ≤ eventProbability p A := by
  apply finiteExpect_nonneg
  intro a
  split_ifs <;> norm_num

theorem eventProbability_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) (A : Finset α) : eventProbability p A ≤ 1 := by
  have h := finiteExpect_mono p (f := fun a => if a ∈ A then (1 : ℝ) else 0)
    (g := fun _ => 1) (fun a => by dsimp; split_ifs <;> norm_num)
  simpa [finiteExpect_const] using h

noncomputable def fillFailure {α : Type*} (p : PMF (Option α)) (fallback : α) : PMF α :=
  p.map (fun value => value.getD fallback)

theorem fillFailure_expectation_formula {α : Type*} [Fintype α] [Nonempty α]
    (p : PMF (Option α)) (heq : ∀ a b, p (some a) = p (some b))
    (fallback : α) (f : α → ℝ) :
    finiteExpect (fillFailure p fallback) f = (p none).toReal * f fallback +
      (1 - (p none).toReal) * finiteExpect (PMF.uniformOfFintype α) f := by
  rw [fillFailure, finiteExpect_map, finiteExpect_uniform]
  simp only [finiteExpect, Fintype.sum_option, Option.getD_none, Option.getD_some]
  simp_rw [option_equal_success_mass p heq]
  rw [← mul_sum]
  simp only [div_eq_mul_inv]
  ring

theorem finiteExpect_unit_bounds {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) : 0 ≤ finiteExpect p f ∧ finiteExpect p f ≤ 1 := by
  refine ⟨finiteExpect_nonneg p (fun a => (hf a).1), ?_⟩
  exact (finiteExpect_mono p (fun a => (hf a).2)).trans_eq (finiteExpect_const p 1)

theorem fillFailure_test_error {α : Type*} [Fintype α] [Nonempty α]
    (p : PMF (Option α)) (heq : ∀ a b, p (some a) = p (some b))
    (fallback : α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    |finiteExpect (fillFailure p fallback) f - finiteExpect (PMF.uniformOfFintype α) f| ≤
      (p none).toReal := by
  rw [fillFailure_expectation_formula p heq]
  obtain ⟨h0, h1⟩ := finiteExpect_unit_bounds (PMF.uniformOfFintype α) f hf
  obtain ⟨hf0, hf1⟩ := hf fallback
  have hp : 0 ≤ (p none).toReal := ENNReal.toReal_nonneg
  apply abs_le.mpr
  constructor <;> nlinarith

theorem fillFailure_event_formula {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (p : PMF (Option α)) (heq : ∀ a b, p (some a) = p (some b))
    (fallback : α) (A : Finset α) :
    eventProbability (fillFailure p fallback) A =
      (p none).toReal * (if fallback ∈ A then 1 else 0) +
      (1 - (p none).toReal) * eventProbability (PMF.uniformOfFintype α) A := by
  exact fillFailure_expectation_formula p heq fallback _

theorem fillFailure_event_error {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (p : PMF (Option α)) (heq : ∀ a b, p (some a) = p (some b))
    (fallback : α) (A : Finset α) :
    |eventProbability (fillFailure p fallback) A -
      eventProbability (PMF.uniformOfFintype α) A| ≤ (p none).toReal := by
  rw [fillFailure_event_formula p heq]
  have h0 := eventProbability_nonneg (PMF.uniformOfFintype α) A
  have h1 := eventProbability_le_one (PMF.uniformOfFintype α) A
  have hp : 0 ≤ (p none).toReal := ENNReal.toReal_nonneg
  by_cases ha : fallback ∈ A
  · rw [if_pos ha]
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  · rw [if_neg ha]
    rw [abs_of_nonpos (by nlinarith)]
    nlinarith

theorem boundedUniform_event_error (m trials : ℕ) [NeZero m]
    (fallback : Fin m) (A : Finset (Fin m)) :
    |eventProbability (fillFailure (boundedUniform m trials) fallback) A -
      eventProbability (PMF.uniformOfFintype (Fin m)) A| ≤ (1 / 2 : ℝ) ^ trials :=
  (fillFailure_event_error _ (boundedUniform_equal_success m trials) fallback A).trans
    (boundedUniform_failure m trials (NeZero.pos m))

end GeneralizedSorting
