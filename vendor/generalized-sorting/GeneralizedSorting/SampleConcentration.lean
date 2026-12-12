import GeneralizedSorting.SampleMoments
import GeneralizedSorting.RejectionError

/-! Finite second-moment concentration and union bounds. Polynomially many
query-free samples are sufficient for the balanced predictor; no exponential
tail or optimal computation bound is needed for the eventual sorting theorem.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

theorem finite_markov {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) (g : α → ℝ) (A : Finset α) (B : ℝ) (hB : 0 < B)
    (hzero : ∀ a, 0 ≤ g a) (hA : ∀ a ∈ A, B ≤ g a) :
    eventProbability p A ≤ finiteExpect p g / B := by
  have hpoint : ∀ a, B * (if a ∈ A then 1 else 0) ≤ g a := by
    intro a
    by_cases ha : a ∈ A
    · simpa [ha] using hA a ha
    · simpa [ha] using hzero a
  have h := finiteExpect_mono p hpoint
  rw [finiteExpect_mul_const] at h
  apply (le_div_iff₀ hB).mpr
  simpa [eventProbability, mul_comm] using h

theorem unit_second_moment_le_one {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    finiteExpect p (fun a => (f a - finiteExpect p f) ^ 2) ≤ 1 := by
  obtain ⟨h0, h1⟩ := finiteExpect_unit_bounds p f hf
  have hp : ∀ a, (f a - finiteExpect p f) ^ 2 ≤ 1 := by
    intro a
    obtain ⟨ha0, ha1⟩ := hf a
    nlinarith
  exact (finiteExpect_mono p hp).trans_eq (finiteExpect_const p 1)

noncomputable def deviationEvent {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) (f : α → ℝ) (count : ℕ) (ε : ℝ) : Finset (Fin count → α) := by
  classical
  exact Finset.univ.filter (fun samples => ε * count < |centeredSum f (finiteExpect p f) samples|)

theorem sampleVector_deviation_bound {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1)
    (count : ℕ) (hc : 0 < count) (ε : ℝ) (he : 0 < ε) :
    eventProbability (sampleVector p count) (deviationEvent p f count ε) ≤
      1 / ((count : ℝ) * ε ^ 2) := by
  classical
  have hc0 : (0 : ℝ) < count := by exact_mod_cast hc
  have hB : 0 < (ε * count) ^ 2 := by positivity
  have hm := finite_markov (sampleVector p count)
    (fun samples => centeredSum f (finiteExpect p f) samples ^ 2)
    (deviationEvent p f count ε) ((ε * count) ^ 2) hB
    (fun samples => sq_nonneg _) (by
      intro samples hs
      have hlt : ε * count < |centeredSum f (finiteExpect p f) samples| := by
        simpa [deviationEvent] using hs
      have hz : 0 ≤ ε * (count : ℝ) := by positivity
      nlinarith [sq_abs (centeredSum f (finiteExpect p f) samples)])
  rw [centeredSum_second_moment] at hm
  calc
    _ ≤ ((count : ℝ) * finiteExpect p (fun a => (f a - finiteExpect p f) ^ 2)) /
        (ε * count) ^ 2 := hm
    _ ≤ (count : ℝ) / (ε * count) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hB)
      have h := unit_second_moment_le_one p f hf
      nlinarith
    _ = _ := by field_simp

theorem eventProbability_mono {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) {A B : Finset α} (h : A ⊆ B) : eventProbability p A ≤ eventProbability p B := by
  apply finiteExpect_mono
  intro a
  by_cases ha : a ∈ A
  · simp [ha, h ha]
  · simp only [if_neg ha]
    split_ifs <;> norm_num

theorem eventProbability_union_le {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) (A B : Finset α) :
    eventProbability p (A ∪ B) ≤ eventProbability p A + eventProbability p B := by
  rw [eventProbability, eventProbability, eventProbability, ← finiteExpect_add]
  apply finiteExpect_mono
  intro a
  by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;> simp [ha, hb]

theorem eventProbability_biUnion_le {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (p : PMF α) (S : Finset ι) (A : ι → Finset α) :
    eventProbability p (S.biUnion A) ≤ ∑ i ∈ S, eventProbability p (A i) := by
  induction S using Finset.induction_on with
  | empty => simp [eventProbability, finiteExpect_const]
  | @insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (eventProbability_union_le p (A a) (S.biUnion A)).trans (add_le_add_left ih _)

end GeneralizedSorting
