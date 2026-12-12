import GeneralizedSorting.TestSupport

namespace GeneralizedSorting

open Finset
open scoped BigOperators

theorem pmf_point_expectation {α : Type*} [Fintype α] [DecidableEq α] (p : PMF α) (a : α) :
    (p a).toReal = finiteExpect p (fun x => if x = a then 1 else 0) := by
  classical
  simp [finiteExpect]

theorem optionBind_failure {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (Option α)) (q : α → PMF (Option β)) (b : ℝ) (hb : 0 ≤ b)
    (hq : ∀ a, some a ∈ p.support → (q a none).toReal ≤ b) :
    ((p.bind (fun choice => match choice with | none => PMF.pure none | some a => q a)) none).toReal ≤
      (p none).toReal + b := by
  classical
  rw [pmf_point_expectation, finiteExpect_bind]
  calc
    _ ≤ finiteExpect p (fun choice => (if choice = none then 1 else 0) + b) := by
      apply finiteExpect_mono_support
      intro choice hc
      cases choice with
      | none => simp only [finiteExpect_pure, if_true]; linarith
      | some a =>
        rw [← pmf_point_expectation]
        simpa using hq a hc
    _ = _ := by rw [finiteExpect_add, finiteExpect_const, ← pmf_point_expectation]

end GeneralizedSorting
