import GeneralizedSorting.BucketQueryBound
import GeneralizedSorting.HistoricalHalving

/-! Quantitative consequences of successful bucket outputs: the historical
unresolved set halves, retained core errors total at most N, and all original
edges remain covered. Adaptive execution is composed separately.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

def bucketUnion {N : ℕ} (parts : ℕ → ℕ → Finset (Fin N × Fin N)) :=
  (degreeIndices N).biUnion (fun i => (degreeIndices N).biUnion (parts i))

theorem bucketUnion_card_le {N : ℕ} (parts : ℕ → ℕ → Finset (Fin N × Fin N)) :
    (bucketUnion parts).card ≤ ∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N, (parts i j).card := by
  apply (card_biUnion_le).trans
  exact sum_le_sum (fun i _ => card_biUnion_le)

theorem bucketFamily_discarded_halving {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (outputs : ℕ → ℕ → BucketState N) (h : HiddenOrder G)
    (hgood : ∀ i ∈ degreeIndices N, ∀ j ∈ degreeIndices N,
      BucketSuccess h (edgeBucket entry.arcs i j) (bucketThreshold N entry.arcs.card i j)
        (2 * (2 ^ i + 2 ^ j)) (outputs i j))
    (hn : 0 < N) (hm : 0 < entry.arcs.card)
    (hdense : 16 * (N : ℝ) * Real.sqrt (((degreeIndices N).card : ℝ) * N) ≤ entry.arcs.card) :
    2 * (bucketUnion (fun i j => (outputs i j).discarded)).card ≤ entry.arcs.card := by
  have hs := integer_historical_halving entry.arcs (fun i j => (outputs i j).discarded)
    (fun i j => (outputs i j).core)
    (fun i hi j hj => (hgood i hi j hj).1.discarded)
    (fun i hi j hj => (hgood i hi j hj).1.history) hn hm hdense
  have hu : ((bucketUnion (fun i j => (outputs i j).discarded)).card : ℝ) ≤
      ∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N, ((outputs i j).discarded.card : ℝ) := by
    exact_mod_cast bucketUnion_card_le (fun i j => (outputs i j).discarded)
  have hb : 2 * ((bucketUnion (fun i j => (outputs i j).discarded)).card : ℝ) ≤ entry.arcs.card := by linarith
  exact_mod_cast hb

theorem bucketFamily_core_errors {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (outputs : ℕ → ℕ → BucketState N) (h : HiddenOrder G)
    (hgood : ∀ i ∈ degreeIndices N, ∀ j ∈ degreeIndices N,
      BucketSuccess h (edgeBucket entry.arcs i j) (bucketThreshold N entry.arcs.card i j)
        (2 * (2 ^ i + 2 ^ j)) (outputs i j)) :
    (arcErrors h (bucketUnion (fun i j => (outputs i j).core))).card ≤ N := by
  have heq : arcErrors h (bucketUnion (fun i j => (outputs i j).core)) =
      bucketUnion (fun i j => arcErrors h (outputs i j).core) := by
    ext e
    simp only [arcErrors, bucketUnion, mem_filter, mem_biUnion]
    constructor
    · rintro ⟨⟨i, hi, j, hj, he⟩, hb⟩
      exact ⟨i, hi, j, hj, he, hb⟩
    · rintro ⟨i, hi, j, hj, he, hb⟩
      exact ⟨⟨i, hi, j, hj, he⟩, hb⟩
  rw [heq]
  have hs := degreeBucket_errors_sum entry.arcs (fun i j => (arcErrors h (outputs i j).core).card) (by
    intro i hi j hj
    have herr := degreeBucket_success_error h _ _ i j _ (hgood i hi j hj)
    exact herr.trans (card_le_card (hgood i hi j hj).1.core))
  have hsN : (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N, (arcErrors h (outputs i j).core).card) ≤ N := by
    exact_mod_cast hs
  exact (bucketUnion_card_le _).trans hsN

theorem bucketFamily_cover {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (outputs : ℕ → ℕ → BucketState N) (h : HiddenOrder G)
    (hgood : ∀ i ∈ degreeIndices N, ∀ j ∈ degreeIndices N,
      BucketInvariant h (edgeBucket entry.arcs i j) (bucketThreshold N entry.arcs.card i j) (outputs i j)) :
    entry.arcs ⊆ bucketUnion (fun i j => (outputs i j).core) ∪
      bucketUnion (fun i j => (outputs i j).discarded) ∪ bucketUnion (fun i j => (outputs i j).resolved) := by
  intro e he
  let i := Nat.clog 2 (arcDegree entry.arcs e.1)
  let j := Nat.clog 2 (arcDegree entry.arcs e.2)
  have hi : i ∈ degreeIndices N := degree_class_in_indices entry.arcs e.1
  have hj : j ∈ degreeIndices N := degree_class_in_indices entry.arcs e.2
  have hc := (hgood i hi j hj).cover (mem_own_edgeBucket he)
  have memUnion : ∀ parts : ℕ → ℕ → Finset (Fin N × Fin N), e ∈ parts i j → e ∈ bucketUnion parts := by
    intro parts hp
    exact mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr ⟨j, hj, hp⟩⟩
  rcases mem_union.mp hc with hcd | hr
  · rcases mem_union.mp hcd with hc | hd
    · exact mem_union_left _ (mem_union_left _ (memUnion _ hc))
    · exact mem_union_left _ (mem_union_right _ (memUnion _ hd))
  · exact mem_union_right _ (memUnion _ hr)

end GeneralizedSorting
