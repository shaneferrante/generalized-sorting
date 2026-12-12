import GeneralizedSorting.RejectionError

/-! Exponential-moment accounting for uniformly sampled records with tied
expiration times. These are generic finite probability lemmas, not yet a proof
of the full repair query tail. -/

namespace GeneralizedSorting
open Finset
open scoped BigOperators

def recordFuture {α : Type*} [DecidableEq α] (S : Finset α) (expiry : α → ℕ) (x : α) : Finset α :=
  S.filter (fun y => expiry x < expiry y)

theorem record_future_sum {α : Type*} [DecidableEq α] (S : Finset α) (expiry : α → ℕ) :
    2 * (∑ x ∈ S, ((recordFuture S expiry x).card + 1)) ≤ S.card * (S.card + 1) := by
  have hrow : ∀ x ∈ S,
      (recordFuture S expiry x).card + (S.filter (fun y => expiry y < expiry x)).card + 1 ≤ S.card := by
    intro x hx
    have hd : Disjoint (recordFuture S expiry x) (S.filter (fun y => expiry y < expiry x)) := by
      apply disjoint_left.mpr
      intro y hy hz
      exact lt_asymm (mem_filter.mp hy).2 (mem_filter.mp hz).2
    have hs : recordFuture S expiry x ∪ S.filter (fun y => expiry y < expiry x) ⊆ S.erase x := by
      intro y hy
      rcases mem_union.mp hy with hy | hy
      · exact mem_erase.mpr ⟨fun he => (ne_of_lt (mem_filter.mp hy).2) (congrArg expiry he.symm),
          (mem_filter.mp hy).1⟩
      · exact mem_erase.mpr ⟨fun he => (ne_of_lt (mem_filter.mp hy).2) (congrArg expiry he),
          (mem_filter.mp hy).1⟩
    have hc := card_le_card hs
    rw [card_union_of_disjoint hd, card_erase_of_mem hx] at hc
    have hp := card_pos.mpr ⟨x, hx⟩
    omega
  have he : (∑ x ∈ S, (recordFuture S expiry x).card) =
      ∑ x ∈ S, (S.filter (fun y => expiry y < expiry x)).card := by
    simp only [recordFuture, card_eq_sum_ones, sum_filter]
    exact sum_comm
  have hb := sum_le_sum hrow
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hb
  rw [← he] at hb
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  nlinarith

theorem record_average_bound {α : Type*} [DecidableEq α] (S : Finset α) (expiry : α → ℕ)
    (hs : S.Nonempty) :
    (2 : ℝ) * (∑ x ∈ S, ((recordFuture S expiry x).card + 1 : ℝ)) / S.card ≤ S.card + 1 := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  apply (div_le_iff₀ hc).mpr
  have he := record_future_sum S expiry
  rw [mul_comm (S.card + 1 : ℝ)]
  exact_mod_cast he

/-- Wrong candidates can be retried without increasing the record potential;
only correct candidates receive the factor two for a new certificate. -/
theorem record_mixture_sum {α : Type*} [DecidableEq α] (S A : Finset α)
    (expiry : α → ℕ) (ha : A ⊆ S) :
    (∑ x ∈ S, if x ∈ A then 2 * ((recordFuture A expiry x).card + 1) else A.card + 1) ≤
      S.card * (A.card + 1) := by
  have hp : S.filter (fun x => x ∈ A) = A := by ext x; simp; exact fun h => ha h
  have hn : S.filter (fun x => x ∉ A) = S \ A := by ext x; simp
  rw [sum_ite, hp, hn, ← mul_sum]
  simp only [sum_const, smul_eq_mul, card_sdiff_of_subset ha]
  have hc := card_le_card ha
  have hb := record_future_sum A expiry
  have he := Nat.sub_add_cancel hc
  nlinarith


/-- An exponential moment bounds the count tail, for any finite law. -/
theorem exponential_count_tail {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) (count : α → ℕ) (R : ℕ) (B : ℝ)
    (hm : finiteExpect p (fun a => (2 : ℝ) ^ count a) ≤ B) :
    eventProbability p (univ.filter (fun a => R ≤ count a)) ≤ B / (2 : ℝ) ^ R := by
  have hp : 0 < (2 : ℝ) ^ R := by positivity
  apply (le_div_iff₀ hp).mpr
  have hb : finiteExpect p (fun a => (2 : ℝ) ^ R *
      (if a ∈ univ.filter (fun a => R ≤ count a) then 1 else 0)) ≤
      finiteExpect p (fun a => (2 : ℝ) ^ count a) := by
    apply finiteExpect_mono
    intro a
    by_cases ha : R ≤ count a
    · simp only [mem_filter, mem_univ, true_and, if_pos ha, mul_one]
      exact pow_le_pow_right₀ (by norm_num) ha
    · simp only [mem_filter, mem_univ, true_and, if_neg ha, mul_zero]
      positivity
  rw [finiteExpect_mul_const] at hb
  simpa only [eventProbability, mul_comm] using hb.trans hm

end GeneralizedSorting
