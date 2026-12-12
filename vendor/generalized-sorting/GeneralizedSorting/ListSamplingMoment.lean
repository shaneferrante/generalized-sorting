import GeneralizedSorting.ListSampling
import GeneralizedSorting.RecordMoment

/-! Successful bounded samples have subprobability expectation dominated by an
ideal uniform draw. Failure contributes zero; no conditioning of an adaptive
whole execution is used. -/

namespace GeneralizedSorting
open Finset
open scoped BigOperators

theorem option_equal_success_expectation {α : Type*} [Fintype α] [Nonempty α]
    (p : PMF (Option α)) (heq : ∀ a b, p (some a) = p (some b)) (f : α → ℝ) :
    finiteExpect p (fun a => a.elim 0 f) =
      (1 - (p none).toReal) * finiteExpect (PMF.uniformOfFintype α) f := by
  rw [finiteExpect_uniform]
  simp only [finiteExpect, Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero, zero_add]
  simp_rw [option_equal_success_mass p heq]
  rw [← mul_sum]
  simp only [div_eq_mul_inv]
  ring

theorem option_uniform_subexpect {α : Type*} [Fintype α] [Nonempty α]
    (p : PMF (Option α)) (heq : ∀ a b, p (some a) = p (some b)) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    finiteExpect p (fun a => a.elim 0 f) ≤ finiteExpect (PMF.uniformOfFintype α) f := by
  rw [option_equal_success_expectation p heq]
  have hn := finiteExpect_nonneg (PMF.uniformOfFintype α) hf
  have hp : 0 ≤ (p none).toReal := ENNReal.toReal_nonneg
  nlinarith

theorem sampleListProgram_subexpect {α : Type*} [Fintype α]
    (xs : List α) (trials : ℕ) (hx : xs ≠ []) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    finiteExpect (sampleListProgram xs trials).law (fun a => a.elim 0 f) ≤
      (xs.length : ℝ)⁻¹ * ∑ j : Fin xs.length, f (xs.get j) := by
  letI : NeZero xs.length := ⟨ne_of_gt (List.length_pos_iff.mpr hx)⟩
  rw [sampleListProgram_law, finiteExpect_map]
  have he : (fun i : Option (Fin xs.length) => (i.map (fun j => xs.get j)).elim 0 f) =
      (fun i => i.elim 0 (fun j => f (xs.get j))) := by
    funext i
    cases i <;> rfl
  rw [he]
  have hb := option_uniform_subexpect (boundedUniform xs.length trials)
    (boundedUniform_equal_success xs.length trials) (fun j => f (xs.get j)) (fun j => hf (xs.get j))
  simpa only [finiteExpect_uniform, Fintype.card_fin] using hb

end GeneralizedSorting
