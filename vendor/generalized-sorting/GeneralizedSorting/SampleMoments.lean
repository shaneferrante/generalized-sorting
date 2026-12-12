import GeneralizedSorting.RepeatedSamples

/-! Exact first and second centered moments of the implemented independent
sample vector. Finite PMF identities suffice; no measure-theoretic independence
or concentration theorem is assumed as an algorithmic primitive.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

noncomputable def centeredSum {α : Type*} {count : ℕ} (f : α → ℝ) (μ : ℝ)
    (samples : Fin count → α) : ℝ := ∑ i, (f (samples i) - μ)

theorem centeredSum_cons {α : Type*} {count : ℕ} (f : α → ℝ) (μ : ℝ)
    (a : α) (rest : Fin count → α) :
    centeredSum f μ (Fin.cons a rest) = (f a - μ) + centeredSum f μ rest := by
  simp [centeredSum, Fin.sum_univ_succ]
  ring

theorem centeredSum_expectation {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) (count : ℕ) :
    finiteExpect (sampleVector p count) (centeredSum f (finiteExpect p f)) = 0 := by
  induction count with
  | zero => simp [sampleVector, finiteExpect_pure, centeredSum]
  | succ count ih =>
    rw [sampleVector_expect_succ]
    simp_rw [centeredSum_cons]
    simp_rw [finiteExpect_add, finiteExpect_const, ih, add_zero]
    rw [finiteExpect_sub, finiteExpect_const]
    ring

theorem finiteExpect_add_square {α : Type*} [Fintype α] (p : PMF α) (g : α → ℝ) (c : ℝ) :
    finiteExpect p (fun a => (c + g a) ^ 2) = c ^ 2 +
      2 * c * finiteExpect p g + finiteExpect p (fun a => g a ^ 2) := by
  have hf : (fun a => (c + g a) ^ 2) = (fun a => c ^ 2 + (2 * c) * g a + g a ^ 2) := by
    funext a
    ring
  rw [hf, finiteExpect_add, finiteExpect_add, finiteExpect_const, finiteExpect_mul_const]

theorem centeredSum_second_moment {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) (count : ℕ) :
    finiteExpect (sampleVector p count) (fun samples => centeredSum f (finiteExpect p f) samples ^ 2) =
      (count : ℝ) * finiteExpect p (fun a => (f a - finiteExpect p f) ^ 2) := by
  induction count with
  | zero => simp [sampleVector, finiteExpect_pure, centeredSum]
  | succ count ih =>
    rw [sampleVector_expect_succ]
    simp_rw [centeredSum_cons, finiteExpect_add_square, centeredSum_expectation,
      mul_zero, add_zero, ih]
    rw [finiteExpect_add, finiteExpect_const, Nat.cast_add_one]
    ring

end GeneralizedSorting
