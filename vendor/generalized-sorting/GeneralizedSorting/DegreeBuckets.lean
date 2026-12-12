import GeneralizedSorting.GlobalPeeling
import Mathlib.Data.Nat.Log

/-! Executable degree classification and the finite premises used in global
peeling. Arcs are stored once in their predicted direction. The counting lemmas
also hold for arbitrary arc sets, so no hidden-order data is used here.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

def arcDegree {N : ℕ} (P : Finset (Fin N × Fin N)) (v : Fin N) : ℕ :=
  (P.filter (fun e => e.1 = v)).card + (P.filter (fun e => e.2 = v)).card

theorem sum_arcDegree {N : ℕ} (P : Finset (Fin N × Fin N)) :
    (∑ v : Fin N, arcDegree P v) = 2 * P.card := by
  have hout : (∑ v : Fin N, (P.filter (fun e => e.1 = v)).card) = P.card := by
    simpa using sum_card_fiberwise_eq_card_filter P (univ : Finset (Fin N)) Prod.fst
  have hin : (∑ v : Fin N, (P.filter (fun e => e.2 = v)).card) = P.card := by
    simpa using sum_card_fiberwise_eq_card_filter P (univ : Finset (Fin N)) Prod.snd
  simp only [arcDegree, sum_add_distrib, hout, hin]
  omega

theorem arcDegree_le_twice_vertices {N : ℕ} (P : Finset (Fin N × Fin N))
    (v : Fin N) : arcDegree P v ≤ 2 * N := by
  have hout : (P.filter (fun e => e.1 = v)).card ≤ N := by
    have hsub : P.filter (fun e => e.1 = v) ⊆ ({v} : Finset (Fin N)) ×ˢ univ := by
      intro e he
      exact mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp he).2, mem_univ _⟩
    simpa using card_le_card hsub
  have hin : (P.filter (fun e => e.2 = v)).card ≤ N := by
    have hsub : P.filter (fun e => e.2 = v) ⊆ (univ : Finset (Fin N)) ×ˢ {v} := by
      intro e he
      exact mem_product.mpr ⟨mem_univ _, mem_singleton.mpr (mem_filter.mp he).2⟩
    simpa using card_le_card hsub
  dsimp [arcDegree]
  omega

theorem arcDegree_pos_of_mem {N : ℕ} {P : Finset (Fin N × Fin N)}
    {e : Fin N × Fin N} (he : e ∈ P) :
    0 < arcDegree P e.1 ∧ 0 < arcDegree P e.2 := by
  have hout : 0 < (P.filter (fun a => a.1 = e.1)).card :=
    card_pos.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
  have hin : 0 < (P.filter (fun a => a.2 = e.2)).card :=
    card_pos.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
  dsimp [arcDegree]
  omega

theorem pow_clog_le_twice {d : ℕ} (hd : 0 < d) : 2 ^ Nat.clog 2 d ≤ 2 * d := by
  by_cases hsmall : d ≤ 1
  · have heq : d = 1 := by omega
    simp [heq]
  · have hlarge : 1 < d := by omega
    have hc : 0 < Nat.clog 2 d := Nat.clog_pos (by decide) (by omega)
    have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hlarge
    have hexp : Nat.clog 2 d = (Nat.clog 2 d).pred + 1 :=
      (Nat.succ_pred_eq_of_pos hc).symm
    calc
      2 ^ Nat.clog 2 d = 2 ^ (Nat.clog 2 d).pred * 2 := by
        conv_lhs => rw [hexp]
        rw [pow_succ]
      _ ≤ 2 * d := by omega

def degreeBucket {N : ℕ} (P : Finset (Fin N × Fin N)) (i : ℕ) : Finset (Fin N) :=
  univ.filter (fun v => 0 < arcDegree P v ∧ Nat.clog 2 (arcDegree P v) = i)

def degreeIndices (N : ℕ) : Finset ℕ := range (Nat.clog 2 (2 * N) + 1)

@[simp] theorem mem_degreeBucket {N : ℕ} {P : Finset (Fin N × Fin N)}
    {i : ℕ} {v : Fin N} : v ∈ degreeBucket P i ↔
      0 < arcDegree P v ∧ Nat.clog 2 (arcDegree P v) = i := by
  simp [degreeBucket]

theorem degree_class_in_indices {N : ℕ} (P : Finset (Fin N × Fin N)) (v : Fin N) :
    Nat.clog 2 (arcDegree P v) ∈ degreeIndices N := by
  have h := Nat.clog_mono_right 2 (arcDegree_le_twice_vertices P v)
  simpa [degreeIndices] using Nat.lt_succ_of_le h

theorem degreeBucket_disjoint {N : ℕ} (P : Finset (Fin N × Fin N)) (s : Finset ℕ) :
    s.toSet.PairwiseDisjoint (degreeBucket P) := by
  intro i hi j hj hij
  apply disjoint_left.mpr
  intro v hvi hvj
  exact hij ((mem_degreeBucket.mp hvi).2.symm.trans (mem_degreeBucket.mp hvj).2)

theorem degreeBucket_bounds {N : ℕ} {P : Finset (Fin N × Fin N)} {i : ℕ}
    {v : Fin N} (hv : v ∈ degreeBucket P i) :
    arcDegree P v ≤ 2 ^ i ∧ 2 ^ i ≤ 2 * arcDegree P v := by
  rcases mem_degreeBucket.mp hv with ⟨hd, hi⟩
  rw [← hi]
  exact ⟨Nat.le_pow_clog (by decide) _, pow_clog_le_twice hd⟩

theorem sum_degreeBucket_card_le {N : ℕ} (P : Finset (Fin N × Fin N)) (s : Finset ℕ) :
    (∑ i ∈ s, (degreeBucket P i).card) ≤ N := by
  rw [← card_biUnion (degreeBucket_disjoint P s)]
  exact (card_le_univ _).trans_eq (Fintype.card_fin N)

theorem sum_degreeBucket_weight_le {N : ℕ} (P : Finset (Fin N × Fin N)) (s : Finset ℕ) :
    (∑ i ∈ s, 2 ^ i * (degreeBucket P i).card) ≤ 4 * P.card := by
  calc
    _ = ∑ i ∈ s, ∑ v ∈ degreeBucket P i, 2 ^ i := by simp [mul_comm]
    _ ≤ ∑ i ∈ s, ∑ v ∈ degreeBucket P i, 2 * arcDegree P v := by
      apply sum_le_sum
      intro i hi
      exact sum_le_sum (fun v hv => (degreeBucket_bounds hv).2)
    _ = ∑ v ∈ s.biUnion (degreeBucket P), 2 * arcDegree P v := by
      rw [sum_biUnion (degreeBucket_disjoint P s)]
    _ ≤ ∑ v : Fin N, 2 * arcDegree P v := sum_le_sum_of_subset (subset_univ _)
    _ = 4 * P.card := by rw [← mul_sum, sum_arcDegree]; omega

def edgeBucket {N : ℕ} (P : Finset (Fin N × Fin N)) (i j : ℕ) :
    Finset (Fin N × Fin N) :=
  P.filter (fun e => e.1 ∈ degreeBucket P i ∧ e.2 ∈ degreeBucket P j)

theorem edgeBucket_support {N : ℕ} (P : Finset (Fin N × Fin N)) (i j : ℕ)
    {e : Fin N × Fin N} (he : e ∈ edgeBucket P i j) :
    e.1 ∈ degreeBucket P i ∧ e.2 ∈ degreeBucket P j := (mem_filter.mp he).2

theorem mem_own_edgeBucket {N : ℕ} {P : Finset (Fin N × Fin N)}
    {e : Fin N × Fin N} (he : e ∈ P) :
    e ∈ edgeBucket P (Nat.clog 2 (arcDegree P e.1)) (Nat.clog 2 (arcDegree P e.2)) := by
  have hp := arcDegree_pos_of_mem he
  simp [edgeBucket, he, hp.1, hp.2]

/-- Every arc is in exactly the bucket given by the two endpoint classes. -/
theorem edgeBucket_partition {N : ℕ} (P : Finset (Fin N × Fin N)) :
    (degreeIndices N).biUnion (fun i => (degreeIndices N).biUnion (edgeBucket P i)) = P := by
  ext e
  constructor
  · intro he
    rcases mem_biUnion.mp he with ⟨i, _, hi⟩
    rcases mem_biUnion.mp hi with ⟨j, _, hj⟩
    exact (mem_filter.mp hj).1
  · intro he
    exact mem_biUnion.mpr ⟨_, degree_class_in_indices P e.1,
      mem_biUnion.mpr ⟨_, degree_class_in_indices P e.2, mem_own_edgeBucket he⟩⟩

theorem edgeBucket_pairwise_disjoint {N : ℕ} (P : Finset (Fin N × Fin N))
    (s : Finset (ℕ × ℕ)) :
    s.toSet.PairwiseDisjoint (fun ij => edgeBucket P ij.1 ij.2) := by
  intro ij hij kl hkl hne
  apply disjoint_left.mpr
  intro e he hf
  have hi := edgeBucket_support P ij.1 ij.2 he
  have hk := edgeBucket_support P kl.1 kl.2 hf
  apply hne
  exact Prod.ext
    ((mem_degreeBucket.mp hi.1).2.symm.trans (mem_degreeBucket.mp hk.1).2)
    ((mem_degreeBucket.mp hi.2).2.symm.trans (mem_degreeBucket.mp hk.2).2)

theorem sum_edgeBucket_card {N : ℕ} (P : Finset (Fin N × Fin N)) :
    (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N, (edgeBucket P i j).card) = P.card := by
  have hu : ((degreeIndices N) ×ˢ (degreeIndices N)).biUnion
      (fun ij => edgeBucket P ij.1 ij.2) = P := by
    ext e
    simp only [mem_biUnion, mem_product, Prod.exists]
    constructor
    · rintro ⟨i, j, _, he⟩
      exact (mem_filter.mp he).1
    · intro he
      exact ⟨_, _, ⟨degree_class_in_indices P e.1, degree_class_in_indices P e.2⟩,
        mem_own_edgeBucket he⟩
  rw [← sum_product (f := fun ij : ℕ × ℕ => (edgeBucket P ij.1 ij.2).card),
    ← card_biUnion (edgeBucket_pairwise_disjoint P _), hu]

/-- This form permits arbitrary certification deletions before each final
peeling call, while keeping the original degrees and edge-count parameter. -/
theorem degree_peel_subsets_halving {N : ℕ} (P : Finset (Fin N × Fin N))
    (buckets : ℕ → ℕ → Finset (Fin N × Fin N))
    (hsub : ∀ i ∈ degreeIndices N, ∀ j ∈ degreeIndices N,
      buckets i j ⊆ edgeBucket P i j)
    (hn : 0 < N) (hm : 0 < P.card)
    (hdense : 16 * (N : ℝ) * Real.sqrt (((degreeIndices N).card : ℝ) * N) ≤ P.card) :
    (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N,
      ((peel (buckets i j) ⌈4 * (2 : ℝ) ^ i * (2 : ℝ) ^ j /
        (2 ^ 25 * (N : ℝ) ^ 2 / P.card)⌉₊).2.card : ℝ)) ≤ (P.card : ℝ) / 2 := by
  apply peel_family_halving (degreeIndices N) (degreeBucket P) buckets P.card hn
    (by exact_mod_cast hm)
  · exact_mod_cast sum_degreeBucket_card_le P (degreeIndices N)
  · exact_mod_cast sum_degreeBucket_weight_le P (degreeIndices N)
  · exact hdense
  · intro i hi j hj e he
    exact edgeBucket_support P i j (hsub i hi j hj he)

/-- Global halving for actual degree buckets and actual executable peeling.
The only quantitative premise is the displayed density condition. -/
theorem degree_peel_halving {N : ℕ} (P : Finset (Fin N × Fin N))
    (hn : 0 < N) (hm : 0 < P.card)
    (hdense : 16 * (N : ℝ) * Real.sqrt (((degreeIndices N).card : ℝ) * N) ≤ P.card) :
    (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N,
      ((peel (edgeBucket P i j) ⌈4 * (2 : ℝ) ^ i * (2 : ℝ) ^ j /
        (2 ^ 25 * (N : ℝ) ^ 2 / P.card)⌉₊).2.card : ℝ)) ≤ (P.card : ℝ) / 2 := by
  exact degree_peel_subsets_halving P (edgeBucket P) (fun _ _ _ _ => Subset.rfl) hn hm hdense

end GeneralizedSorting
