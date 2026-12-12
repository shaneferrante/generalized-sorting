import GeneralizedSorting.Supersaturation
import Mathlib.Algebra.Order.Chebyshev

/-!
# Explicit finite bipartite counting

A Boolean matrix is a bipartite graph. `fourCycleCount` counts ordered choices
of two distinct vertices on each side and divides by four. Thus each unoriented
four-cycle has four representations. All definitions in this file are proof
specifications; the algorithm must use finite Boolean data, not real arithmetic.
-/

namespace GeneralizedSorting.Bipartite

noncomputable section

open Finset
open scoped BigOperators

variable {A B : Type*}

def entry (R : A → B → Bool) (a : A) (b : B) : ℝ := if R a b then 1 else 0

@[simp] theorem entry_mul_self (R : A → B → Bool) (a : A) (b : B) :
    entry R a b * entry R a b = entry R a b := by
  simp only [entry]
  split <;> norm_num

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def edgeCount (R : A → B → Bool) : ℝ := ∑ b, ∑ a, entry R a b

def rightDegree (R : A → B → Bool) (b : B) : ℝ := ∑ a, entry R a b

def codegree (R : A → B → Bool) (a a' : A) : ℝ :=
  ∑ b, entry R a b * entry R a' b

def twoPathCount (R : A → B → Bool) : ℝ :=
  (∑ uv ∈ (univ : Finset A).offDiag, codegree R uv.1 uv.2) / 2

def fourCycleCount (R : A → B → Bool) : ℝ :=
  (∑ uv ∈ (univ : Finset A).offDiag,
    ∑ xy ∈ (univ : Finset B).offDiag,
      (entry R uv.1 xy.1 * entry R uv.2 xy.1) *
      (entry R uv.1 xy.2 * entry R uv.2 xy.2)) / 4

/-- Explicit ordered representations of the four-cycles. -/
def cycleRepresentations (R : A → B → Bool) : Finset ((A × A) × (B × B)) :=
  ((univ : Finset A).offDiag ×ˢ (univ : Finset B).offDiag).filter
    (fun z => R z.1.1 z.2.1 = true ∧ R z.1.2 z.2.1 = true ∧
      R z.1.1 z.2.2 = true ∧ R z.1.2 z.2.2 = true)

omit [DecidableEq A] [DecidableEq B] in
theorem edgeCount_eq_card (R : A → B → Bool) :
    edgeCount R = ((univ.filter (fun ab : A × B => R ab.1 ab.2 = true)).card : ℝ) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Fintype.sum_prod_type]
  unfold edgeCount entry
  exact sum_comm

theorem fourCycleCount_eq_card (R : A → B → Bool) :
    4 * fourCycleCount R = ((cycleRepresentations R).card : ℝ) := by
  unfold fourCycleCount cycleRepresentations
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_product]
  have hterm (uv : A × A) (xy : B × B) :
      (entry R uv.1 xy.1 * entry R uv.2 xy.1) *
      (entry R uv.1 xy.2 * entry R uv.2 xy.2) =
      if R uv.1 xy.1 = true ∧ R uv.2 xy.1 = true ∧
        R uv.1 xy.2 = true ∧ R uv.2 xy.2 = true then (1 : ℝ) else 0 := by
    unfold entry
    split_ifs <;> simp_all
  simp_rw [hterm]
  ring

theorem diagonal_split (f : A × A → ℝ) :
    (∑ a, f (a, a)) + (∑ uv ∈ (univ : Finset A).offDiag, f uv) =
      ∑ a, ∑ a', f (a, a') := by
  calc
    _ = (∑ uv ∈ (univ : Finset A).diag, f uv) +
        (∑ uv ∈ (univ : Finset A).offDiag, f uv) := by rw [sum_diag]
    _ = ∑ uv ∈ (univ : Finset A) ×ˢ univ, f uv := by
      rw [← sum_union (disjoint_diag_offDiag _), diag_union_offDiag]
    _ = _ := by rw [sum_product]

omit [DecidableEq B] in
theorem degree_square_identity (R : A → B → Bool) :
    ∑ b, rightDegree R b ^ 2 = edgeCount R + 2 * twoPathCount R := by
  have split := diagonal_split (fun uv : A × A => codegree R uv.1 uv.2)
  have hdiag : (∑ a, codegree R a a) = edgeCount R := by
    simp only [codegree, entry_mul_self, edgeCount]
    exact sum_comm
  have hall : (∑ a, ∑ a', codegree R a a') = ∑ b, rightDegree R b ^ 2 := by
    simp only [codegree, rightDegree, pow_two, sum_mul_sum]
    calc
      _ = ∑ a, ∑ b, ∑ a', entry R a b * entry R a' b := by
        apply sum_congr rfl
        intro a _
        exact sum_comm
      _ = _ := sum_comm
  rw [hdiag, hall] at split
  unfold twoPathCount
  linarith

omit [Fintype A] [DecidableEq A] in
theorem codegree_square_identity (R : A → B → Bool) (a a' : A) :
    codegree R a a' ^ 2 = codegree R a a' +
      ∑ xy ∈ (univ : Finset B).offDiag,
        (entry R a xy.1 * entry R a' xy.1) *
        (entry R a xy.2 * entry R a' xy.2) := by
  have split := diagonal_split (fun xy : B × B =>
    (entry R a xy.1 * entry R a' xy.1) *
    (entry R a xy.2 * entry R a' xy.2))
  have diag : (∑ b, (entry R a b * entry R a' b) *
      (entry R a b * entry R a' b)) = codegree R a a' := by
    unfold codegree
    apply sum_congr rfl
    intro b _
    calc
      _ = (entry R a b * entry R a b) * (entry R a' b * entry R a' b) := by ring
      _ = _ := by simp
  rw [diag] at split
  rw [codegree, pow_two, sum_mul_sum]
  exact split.symm

theorem total_codegree_square_identity (R : A → B → Bool) :
    (∑ uv ∈ (univ : Finset A).offDiag, codegree R uv.1 uv.2 ^ 2) =
      2 * twoPathCount R + 4 * fourCycleCount R := by
  simp_rw [codegree_square_identity]
  rw [sum_add_distrib]
  unfold twoPathCount fourCycleCount
  ring

omit [DecidableEq B] in
theorem first_moment (R : A → B → Bool) :
    edgeCount R ^ 2 ≤ (Fintype.card B : ℝ) * (2 * twoPathCount R + edgeCount R) := by
  have h : (∑ b, rightDegree R b) ^ 2 ≤
      (Fintype.card B : ℝ) * (∑ b, rightDegree R b ^ 2) := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := univ) (f := rightDegree R))
  change edgeCount R ^ 2 ≤ _ at h
  rw [degree_square_identity] at h
  simpa [add_comm] using h

theorem second_moment (R : A → B → Bool) :
    2 * twoPathCount R ^ 2 ≤
      (Fintype.card A : ℝ) ^ 2 * (2 * fourCycleCount R + twoPathCount R) := by
  have hn0 : (univ : Finset A).offDiag.card ≤ Fintype.card A ^ 2 := by
    rw [offDiag_card, card_univ, pow_two]
    exact Nat.sub_le _ _
  have hn : ((univ : Finset A).offDiag.card : ℝ) ≤ (Fintype.card A : ℝ) ^ 2 := by
    exact_mod_cast hn0
  have hs : 0 ≤ ∑ uv ∈ (univ : Finset A).offDiag, codegree R uv.1 uv.2 ^ 2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have cs := sq_sum_le_card_mul_sum_sq
    (s := (univ : Finset A).offDiag) (f := fun uv => codegree R uv.1 uv.2)
  have hx := cs.trans (mul_le_mul_of_nonneg_right hn hs)
  have ht : (∑ uv ∈ (univ : Finset A).offDiag, codegree R uv.1 uv.2) =
      2 * twoPathCount R := by unfold twoPathCount; ring
  rw [ht, total_codegree_square_identity] at hx
  nlinarith

/-- Rectangular four-cycle supersaturation for an explicit Boolean graph.
This proves Claim 1's constant 1/32, with no graph-counting assumptions. -/
theorem rectangular_supersaturation (R : A → B → Bool)
    (ha : (2 : ℝ) ≤ Fintype.card A) (hb : (2 : ℝ) ≤ Fintype.card B)
    (dense : 2 * ((Fintype.card A : ℝ) * Real.sqrt (Fintype.card B) +
      (Fintype.card B : ℝ) * Real.sqrt (Fintype.card A)) ≤ edgeCount R) :
    edgeCount R ^ 4 / (32 * (Fintype.card A : ℝ) ^ 2 * (Fintype.card B : ℝ) ^ 2)
      ≤ fourCycleCount R := by
  obtain ⟨hp, hright, hleft⟩ := rectangular_density_conditions
    (Fintype.card A) (Fintype.card B) (edgeCount R) ha hb dense
  exact rectangular_moment_bound _ _ _ _ _ (by linarith) (by linarith)
    hp hright hleft (first_moment R) (second_moment R)

end

end GeneralizedSorting.Bipartite
