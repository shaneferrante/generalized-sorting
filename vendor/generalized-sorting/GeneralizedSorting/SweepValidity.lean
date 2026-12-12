import GeneralizedSorting.BucketSweepResult

/-! Deterministic sweep validity holds on every supported execution, even when
statistical accuracy fails. It is separate from the good-event specification.
-/

namespace GeneralizedSorting

open Finset

variable {α : Type*} [DecidableEq α]

def SweepValid {N : ℕ} {G : Input N} (entry : PredictedEdges G) (jobs : α → ℕ × ℕ)
    (h : HiddenOrder G) (done : Finset α) (s : BucketSweepState N α) : Prop :=
  Compatible s.known h.rank ∧ ∀ i ∈ done,
    BucketInvariant h (edgeBucket entry.arcs (jobs i).1 (jobs i).2)
      (bucketThreshold N entry.arcs.card (jobs i).1 (jobs i).2) (s.outputs i)

theorem sweepAccept_valid {N : ℕ} {G : Input N} (entry : PredictedEdges G) (jobs : α → ℕ × ℕ)
    (h : HiddenOrder G) (done : Finset α) (s : BucketSweepState N α)
    (hs : SweepValid entry jobs h done s) (i : α) (out : BucketState N)
    (hout : BucketInvariant h (edgeBucket entry.arcs (jobs i).1 (jobs i).2)
      (bucketThreshold N entry.arcs.card (jobs i).1 (jobs i).2) out) :
    SweepValid entry jobs h (insert i done) (sweepAccept s i out) := by
  refine ⟨hout.known, ?_⟩
  intro j hj
  by_cases hji : j = i
  · subst j; simpa [sweepAccept] using hout
  · simpa [sweepAccept, Function.update_of_ne hji] using hs.2 j ((mem_insert.mp hj).resolve_left hji)

theorem bucketSweepRun_valid {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (jobs : α → ℕ × ℕ) (accuracy : ℕ) (indices : List α) (h : HiddenOrder G)
    (done : Finset α) (s : BucketSweepState N α) (hs : SweepValid entry jobs h done s)
    (out : BucketSweepState N α)
    (ho : out ∈ ((bucketSweepRun entry jobs accuracy indices s).law (fun q => q.answer h)).support) :
    SweepValid entry jobs h (done ∪ indices.toFinset) out := by
  induction indices generalizing done s out with
  | nil =>
    simp only [bucketSweepRun, QueryProgram.law, PMF.mem_support_pure_iff] at ho
    subst out; simpa using hs
  | cons i rest ih =>
    rw [bucketSweepRun, QueryProgram.law_bind] at ho
    obtain ⟨mid, hm, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    have hmid := processBucketProgram_support_invariant entry
      (edgeBucket entry.arcs (jobs i).1 (jobs i).2) s.known _ _ _ _ _ h hs.1 mid hm
    have hout := ih (insert i done) (sweepAccept s i mid)
      (sweepAccept_valid entry jobs h done s hs i mid hmid.2) out ho
    have hsets : done ∪ (i :: rest).toFinset = insert i done ∪ rest.toFinset := by ext x; simp
    rwa [hsets]

theorem allBucketsProgram_valid {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (accuracy : ℕ) (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G) (hQ : Compatible Q h.rank)
    (out : BucketSweepState N (BucketIndex N))
    (ho : out ∈ ((allBucketsProgram entry accuracy Q).law (fun q => q.answer h)).support) :
    SweepValid entry bucketJob h univ out := by
  have hi : SweepValid entry (@bucketJob N) h ∅ (sweepInitial Q) := ⟨hQ, by simp⟩
  have hv := bucketSweepRun_valid entry bucketJob accuracy _ h ∅ (sweepInitial Q) hi out ho
  simpa using hv

theorem sweepFamily_valid {N : ℕ} {G : Input N} (entry : PredictedEdges G) (h : HiddenOrder G)
    (s : BucketSweepState N (BucketIndex N)) (hs : SweepValid entry bucketJob h univ s)
    (i : ℕ) (hi : i ∈ degreeIndices N) (j : ℕ) (hj : j ∈ degreeIndices N) :
    BucketInvariant h (edgeBucket entry.arcs i j) (bucketThreshold N entry.arcs.card i j)
      (sweepFamily s i j) := by
  have hi' : i < Nat.clog 2 (2 * N) + 1 := mem_range.mp hi
  have hj' : j < Nat.clog 2 (2 * N) + 1 := mem_range.mp hj
  simpa [sweepFamily, hi', hj', bucketJob] using hs.2 (⟨i, hi'⟩, ⟨j, hj'⟩) (mem_univ _)

theorem sweep_valid_cover {N : ℕ} {G : Input N} (entry : PredictedEdges G) (h : HiddenOrder G)
    (s : BucketSweepState N (BucketIndex N)) (hs : SweepValid entry bucketJob h univ s) :
    entry.arcs ⊆ bucketUnion (fun i j => (sweepFamily s i j).core) ∪
      bucketUnion (fun i j => (sweepFamily s i j).discarded) ∪
      bucketUnion (fun i j => (sweepFamily s i j).resolved) :=
  bucketFamily_cover entry _ h (sweepFamily_valid entry h s hs)

theorem sweep_valid_resolved {N : ℕ} {G : Input N} (entry : PredictedEdges G) (h : HiddenOrder G)
    (s : BucketSweepState N (BucketIndex N)) (hs : SweepValid entry bucketJob h univ s)
    (hstored : SweepStoredKnown s) (e : Fin N × Fin N)
    (he : e ∈ bucketUnion (fun i j => (sweepFamily s i j).resolved)) :
    underlyingEdges s.known e.1 e.2 := by
  obtain ⟨i, hi, hmem⟩ := mem_biUnion.mp he
  obtain ⟨j, hj, he⟩ := mem_biUnion.mp hmem
  exact ((sweepFamily_valid entry h s hs i hi j hj).answers e he).imp
    (fun he => sweepFamily_stored s hstored i j he) (fun he => sweepFamily_stored s hstored i j he)

end GeneralizedSorting
