import GeneralizedSorting.SampleConcentration

/-! An executable integer-vote majority and its true-support guarantee.
The PMFs and real-valued errors occur only in the analysis, not in the vote.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

def sampleVotes {α : Type*} [DecidableEq α] {count : ℕ}
    (samples : Fin count → α) (A : Finset α) : ℕ :=
  (Finset.univ.filter (fun i => samples i ∈ A)).card

def empiricalMajority {α : Type*} [DecidableEq α] {count : ℕ}
    (samples : Fin count → α) (A : Finset α) : Bool :=
  decide (count ≤ 2 * sampleVotes samples A)

theorem centeredSum_indicator {α : Type*} [DecidableEq α] {count : ℕ}
    (samples : Fin count → α) (A : Finset α) (μ : ℝ) :
    centeredSum (fun a => if a ∈ A then 1 else 0) μ samples =
      (sampleVotes samples A : ℝ) - (count : ℝ) * μ := by
  simp [centeredSum, sum_sub_distrib, sampleVotes, Finset.sum_boole]

theorem eventProbability_compl {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) (A : Finset α) : eventProbability p Aᶜ = 1 - eventProbability p A := by
  have hf : (fun a => if a ∈ Aᶜ then (1 : ℝ) else 0) =
      (fun a => 1 - (if a ∈ A then (1 : ℝ) else 0)) := by
    funext a
    by_cases ha : a ∈ A <;> simp [ha]
  rw [eventProbability, hf, finiteExpect_sub, finiteExpect_const]
  rfl

theorem empiricalMajority_support {α : Type*} [Fintype α] [DecidableEq α]
    (p q : PMF α) (A : Finset α) {count : ℕ} (hc : 0 < count)
    (samples : Fin count → α)
    (hs : samples ∉ deviationEvent p (fun a => if a ∈ A then 1 else 0) count (1 / 8))
    (hpq : |eventProbability p A - eventProbability q A| ≤ 1 / 8) :
    (1 / 4 : ℝ) ≤ eventProbability q (if empiricalMajority samples A then A else Aᶜ) := by
  classical
  have hc0 : (0 : ℝ) < count := by exact_mod_cast hc
  have hs' : |(sampleVotes samples A : ℝ) - (count : ℝ) * eventProbability p A| ≤
      (1 / 8 : ℝ) * count := by
    simpa [deviationEvent, centeredSum_indicator, eventProbability] using hs
  obtain ⟨hslo, hshi⟩ := abs_le.mp hs'
  obtain ⟨hplo, hphi⟩ := abs_le.mp hpq
  by_cases hm : count ≤ 2 * sampleVotes samples A
  · have hm' : (count : ℝ) ≤ 2 * (sampleVotes samples A : ℝ) := by exact_mod_cast hm
    simp only [empiricalMajority, hm, decide_true, ↓reduceIte]
    have hp : (3 / 8 : ℝ) ≤ eventProbability p A := by nlinarith
    linarith
  · have hm' : 2 * (sampleVotes samples A : ℝ) < count := by exact_mod_cast (Nat.lt_of_not_ge hm)
    simp only [empiricalMajority, hm, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [eventProbability_compl]
    have hp : eventProbability p A ≤ (5 / 8 : ℝ) := by nlinarith
    linarith

noncomputable def simultaneousDeviation {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (p : PMF α) (A : ι → Finset α) (count : ℕ) :
    Finset (Fin count → α) :=
  Finset.univ.biUnion (fun i => deviationEvent p (fun a => if a ∈ A i then 1 else 0) count (1 / 8))

theorem simultaneousDeviation_bound {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (p : PMF α) (A : ι → Finset α) (count : ℕ) (hc : 0 < count) :
    eventProbability (sampleVector p count) (simultaneousDeviation p A count) ≤
      64 * (Fintype.card ι : ℝ) / count := by
  classical
  have heach : ∀ i, eventProbability (sampleVector p count)
      (deviationEvent p (fun a => if a ∈ A i then 1 else 0) count (1 / 8)) ≤ 64 / count := by
    intro i
    have h := sampleVector_deviation_bound p (fun a => if a ∈ A i then 1 else 0)
      (fun a => by dsimp; split_ifs <;> norm_num) count hc (1 / 8) (by norm_num)
    convert h using 1; ring
  calc
    _ ≤ ∑ i : ι, eventProbability (sampleVector p count)
        (deviationEvent p (fun a => if a ∈ A i then 1 else 0) count (1 / 8)) :=
      eventProbability_biUnion_le _ _ _
    _ ≤ ∑ _i : ι, (64 : ℝ) / count := sum_le_sum (fun i _ => heach i)
    _ = _ := by simp; ring

theorem empiricalMajority_simultaneous_support {α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (p q : PMF α) (A : ι → Finset α) {count : ℕ} (hc : 0 < count)
    (samples : Fin count → α) (hs : samples ∉ simultaneousDeviation p A count)
    (hpq : ∀ i, |eventProbability p (A i) - eventProbability q (A i)| ≤ 1 / 8) (i : ι) :
    (1 / 4 : ℝ) ≤ eventProbability q
      (if empiricalMajority samples (A i) then A i else (A i)ᶜ) := by
  apply empiricalMajority_support p q (A i) hc samples _ (hpq i)
  intro hi
  exact hs (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)

end GeneralizedSorting
