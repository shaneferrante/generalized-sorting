import GeneralizedSorting.AllBuckets

/-! Extract the actual sweep's core, unresolved and resolved edge sets.
All resolved orientations are present in the final shared knowledge.
-/

namespace GeneralizedSorting

open Finset

def sweepFamily {N : ℕ} (s : BucketSweepState N (BucketIndex N)) (i j : ℕ) : BucketState N :=
  if hi : i < Nat.clog 2 (2 * N) + 1 then
    if hj : j < Nat.clog 2 (2 * N) + 1 then s.outputs (⟨i, hi⟩, ⟨j, hj⟩)
    else bucketInitial ∅ ∅
  else bucketInitial ∅ ∅

theorem sweepFamily_good {N : ℕ} {G : Input N} (entry : PredictedEdges G) (h : HiddenOrder G)
    (s : BucketSweepState N (BucketIndex N)) (hs : SweepGood entry bucketJob h univ s)
    (i : ℕ) (hi : i ∈ degreeIndices N) (j : ℕ) (hj : j ∈ degreeIndices N) :
    BucketSuccess h (edgeBucket entry.arcs i j) (bucketThreshold N entry.arcs.card i j)
      (2 * (2 ^ i + 2 ^ j)) (sweepFamily s i j) := by
  have hi' : i < Nat.clog 2 (2 * N) + 1 := mem_range.mp hi
  have hj' : j < Nat.clog 2 (2 * N) + 1 := mem_range.mp hj
  simpa [sweepFamily, hi', hj', bucketJob] using hs.2 (⟨i, hi'⟩, ⟨j, hj'⟩) (mem_univ _)

theorem sweepFamily_stored {N : ℕ} (s : BucketSweepState N (BucketIndex N))
    (hs : SweepStoredKnown s) (i j : ℕ) : (sweepFamily s i j).known ⊆ s.known := by
  unfold sweepFamily
  split
  · split
    · exact hs _
    · exact empty_subset _
  · exact empty_subset _

theorem sweep_core_errors {N : ℕ} {G : Input N} (entry : PredictedEdges G) (h : HiddenOrder G)
    (s : BucketSweepState N (BucketIndex N)) (hs : SweepGood entry bucketJob h univ s) :
    (arcErrors h (bucketUnion (fun i j => (sweepFamily s i j).core))).card ≤ N :=
  bucketFamily_core_errors entry (sweepFamily s) h (sweepFamily_good entry h s hs)

theorem sweep_discarded_halving {N : ℕ} {G : Input N} (entry : PredictedEdges G) (h : HiddenOrder G)
    (s : BucketSweepState N (BucketIndex N)) (hs : SweepGood entry bucketJob h univ s)
    (hn : 0 < N) (hm : 0 < entry.arcs.card)
    (hdense : 16 * (N : ℝ) * Real.sqrt (((degreeIndices N).card : ℝ) * N) ≤ entry.arcs.card) :
    2 * (bucketUnion (fun i j => (sweepFamily s i j).discarded)).card ≤ entry.arcs.card :=
  bucketFamily_discarded_halving entry (sweepFamily s) h (sweepFamily_good entry h s hs) hn hm hdense

theorem sweep_cover {N : ℕ} {G : Input N} (entry : PredictedEdges G) (h : HiddenOrder G)
    (s : BucketSweepState N (BucketIndex N)) (hs : SweepGood entry bucketJob h univ s) :
    entry.arcs ⊆ bucketUnion (fun i j => (sweepFamily s i j).core) ∪
      bucketUnion (fun i j => (sweepFamily s i j).discarded) ∪
      bucketUnion (fun i j => (sweepFamily s i j).resolved) :=
  bucketFamily_cover entry (sweepFamily s) h (fun i hi j hj => (sweepFamily_good entry h s hs i hi j hj).1)

theorem sweep_resolved_known {N : ℕ} {G : Input N} (entry : PredictedEdges G) (h : HiddenOrder G)
    (s : BucketSweepState N (BucketIndex N)) (hs : SweepGood entry bucketJob h univ s)
    (hstored : SweepStoredKnown s) (e : Fin N × Fin N)
    (he : e ∈ bucketUnion (fun i j => (sweepFamily s i j).resolved)) :
    e ∈ s.known ∨ (e.2, e.1) ∈ s.known := by
  obtain ⟨i, hi, hmem⟩ := mem_biUnion.mp he
  obtain ⟨j, hj, he⟩ := mem_biUnion.mp hmem
  exact ((sweepFamily_good entry h s hs i hi j hj).1.answers e he).imp
    (fun he => sweepFamily_stored s hstored i j he) (fun he => sweepFamily_stored s hstored i j he)

end GeneralizedSorting
