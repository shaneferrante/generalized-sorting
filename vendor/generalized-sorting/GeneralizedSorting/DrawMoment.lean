import GeneralizedSorting.RepairStep
import GeneralizedSorting.ListSamplingMoment
import GeneralizedSorting.TestSupport

namespace GeneralizedSorting
open Finset
open scoped BigOperators

theorem sum_get_toFinset {α : Type*} [DecidableEq α] (xs : List α) (hn : xs.Nodup) (f : α → ℝ) :
    (∑ j : Fin xs.length, f (xs.get j)) = ∑ x ∈ xs.toFinset, f x := by
  rw [← List.sum_ofFn, List.ofFn_comp', List.ofFn_get]
  exact (List.sum_toFinset f hn).symm

theorem drawAction_moment_le {N : ℕ} {G : Input N} {α β : Type*} [Fintype α] [Fintype β]
    (xs : List α) (trials : ℕ) (hx : xs ≠ []) (action : α → QueryProgram G β)
    (oracle : Query G → Bool) (f : β → ℝ) (score : α → ℝ)
    (hs : ∀ a, 0 ≤ score a)
    (ha : ∀ a ∈ xs, finiteExpect ((action a).law oracle) f ≤ score a) :
    finiteExpect ((drawAction xs trials action).law oracle) (fun out => out.elim 0 f) ≤
      (xs.length : ℝ)⁻¹ * ∑ j : Fin xs.length, score (xs.get j) := by
  rw [drawAction, QueryProgram.law_bind, QueryProgram.fromBits_law, finiteExpect_bind]
  apply le_trans ?_ (sampleListProgram_subexpect xs trials hx score hs)
  apply finiteExpect_mono_support
  intro choice hc
  cases choice with
  | none => simp [QueryProgram.law, finiteExpect_pure]
  | some a =>
    rw [QueryProgram.law_map, finiteExpect_map]
    exact ha a (sampleListProgram_support xs trials a hc)

theorem record_mixture_average {α : Type*} [DecidableEq α] (S A : Finset α)
    (expiry : α → ℕ) (ha : A ⊆ S) (hs : S.Nonempty) :
    (S.card : ℝ)⁻¹ * (∑ x ∈ S, if x ∈ A then
      2 * ((recordFuture A expiry x).card + 1 : ℝ) else A.card + 1) ≤ A.card + 1 := by
  have hp : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ hp).mpr
  have hb := record_mixture_sum S A expiry ha
  rw [mul_comm (A.card + 1 : ℝ)]
  exact_mod_cast hb

theorem drawAction_record_moment {N : ℕ} {G : Input N} {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β]
    (xs : List α) (trials : ℕ) (hx : xs ≠ []) (hn : xs.Nodup)
    (A : Finset α) (hA : A ⊆ xs.toFinset) (expiry : α → ℕ) (K : ℝ) (hK : 0 ≤ K)
    (action : α → QueryProgram G β) (oracle : Query G → Bool) (f : β → ℝ)
    (ha : ∀ a ∈ xs, finiteExpect ((action a).law oracle) f ≤
      K * (if a ∈ A then 2 * ((recordFuture A expiry a).card + 1 : ℝ) else A.card + 1)) :
    finiteExpect ((drawAction xs trials action).law oracle) (fun out => out.elim 0 f) ≤
      K * (A.card + 1) := by
  have hs : xs.toFinset.Nonempty := by
    have hp := List.length_pos_iff.mpr hx
    have hc := List.toFinset_card_of_nodup hn
    exact card_pos.mp (by omega)
  have hb := drawAction_moment_le xs trials hx action oracle f
    (fun a => K * (if a ∈ A then 2 * ((recordFuture A expiry a).card + 1 : ℝ) else A.card + 1))
    (by intro a; dsimp only; split <;> positivity) ha
  rw [sum_get_toFinset xs hn (fun a => K * (if a ∈ A then
    2 * ((recordFuture A expiry a).card + 1 : ℝ) else A.card + 1))] at hb
  rw [← mul_sum, ← List.toFinset_card_of_nodup hn] at hb
  have hh := mul_le_mul_of_nonneg_left (record_mixture_average xs.toFinset A expiry hA hs) hK
  exact hb.trans (by nlinarith only [hh])


end GeneralizedSorting
