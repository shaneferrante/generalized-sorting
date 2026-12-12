import GeneralizedSorting.AdaptivePrediction

/-! Exact missed-set probability and a logarithmic integer test schedule.
The schedule uses blocks and a binary ceiling logarithm, so execution never
needs a real logarithm or exponential. These tests will pay comparison queries.
-/

namespace GeneralizedSorting

open Finset

def missEvent {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) (count : ℕ) :
    Finset (Fin count → α) :=
  Finset.univ.filter (fun samples => ∀ i, samples i ∉ A)

theorem missEvent_cons {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α)
    {count : ℕ} (a : α) (rest : Fin count → α) :
    Fin.cons a rest ∈ missEvent A (count + 1) ↔ a ∉ A ∧ rest ∈ missEvent A count := by
  simp [missEvent, Fin.forall_fin_succ]

theorem sampleVector_miss_probability {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) (A : Finset α) (count : ℕ) :
    eventProbability (sampleVector p count) (missEvent A count) =
      (1 - eventProbability p A) ^ count := by
  induction count with
  | zero =>
    simp [sampleVector, eventProbability, finiteExpect_pure, missEvent]
    exact Subsingleton.elim _ _
  | succ count ih =>
    rw [eventProbability, sampleVector_expect_succ]
    have hinner : ∀ a, finiteExpect (sampleVector p count)
        (fun rest => if Fin.cons a rest ∈ missEvent A (count + 1) then (1 : ℝ) else 0) =
        (1 - eventProbability p A) ^ count * (if a ∈ Aᶜ then 1 else 0) := by
      intro a
      by_cases ha : a ∈ A
      · simp [missEvent_cons, ha, finiteExpect_const]
      · simp only [missEvent_cons, ha, not_false_eq_true, true_and,
          mem_compl, if_true, mul_one]
        exact ih
    simp_rw [hinner]
    rw [finiteExpect_mul_const]
    change (1 - eventProbability p A) ^ count * eventProbability p Aᶜ = _
    rw [eventProbability_compl, pow_succ]

theorem half_pow_clog_le (confidence : ℕ) (hc : 0 < confidence) :
    (1 / 2 : ℝ) ^ Nat.clog 2 confidence ≤ (confidence : ℝ)⁻¹ := by
  have hpow : (confidence : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 confidence := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) confidence
  have hcR : (0 : ℝ) < confidence := by exact_mod_cast hc
  rw [one_div_pow, ← one_div]
  exact one_div_le_one_div_of_le hcR hpow

theorem sampleVector_miss_logarithmic {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) (A : Finset α) (R confidence : ℕ) (hc : 0 < confidence)
    (hdensity : 1 ≤ (R : ℝ) * eventProbability p A) :
    eventProbability (sampleVector p (R * Nat.clog 2 confidence))
      (missEvent A (R * Nat.clog 2 confidence)) ≤ (confidence : ℝ)⁻¹ := by
  have hp0 := eventProbability_nonneg p A
  have hp1 := eventProbability_le_one p A
  have hrecip := geometric_reciprocal_bound (eventProbability p A) hp1 R
  have hpow0 : 0 ≤ (1 - eventProbability p A) ^ R := pow_nonneg (by linarith) _
  have hblock : (1 - eventProbability p A) ^ R ≤ (1 / 2 : ℝ) := by
    nlinarith [mul_nonneg hpow0 (sub_nonneg.mpr hdensity)]
  rw [sampleVector_miss_probability, pow_mul]
  exact (pow_le_pow_left₀ hpow0 hblock _).trans (half_pow_clog_le confidence hc)

end GeneralizedSorting
