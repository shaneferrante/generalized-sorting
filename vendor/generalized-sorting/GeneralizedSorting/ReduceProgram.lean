import GeneralizedSorting.SweepValidity

/-! Actual Reduce: run the graph learner, relabel its public edges, and process
all fixed-entry buckets. Proof fields certify legality; they do not inspect the
hidden order. Finite state enumeration below is used only by the probability
analysis, never by the program.
-/

namespace GeneralizedSorting

open Finset

@[ext] theorem PredictedEdges.ext {N : ℕ} {G : Input N} {P Q : PredictedEdges G}
    (h : P.arcs = Q.arcs) : P = Q := by cases P; cases Q; cases h; rfl

instance {N : ℕ} {G : Input N} : DecidableEq (PredictedEdges G) := fun P Q =>
  decidable_of_iff (P.arcs = Q.arcs) ⟨PredictedEdges.ext, congrArg PredictedEdges.arcs⟩

noncomputable instance {N : ℕ} {G : Input N} : Fintype (PredictedEdges G) :=
  Fintype.ofInjective PredictedEdges.arcs (fun _ _ h => PredictedEdges.ext h)

def restrictPredicted {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (S : Finset (Fin N × Fin N)) : PredictedEdges G where
  arcs := entry.arcs ∩ S
  legal := fun he => entry.legal (mem_inter.mp he).1
  asymmetric := fun he hf => entry.asymmetric (mem_inter.mp he).1 (mem_inter.mp hf).1

structure ReduceOutput {N : ℕ} (G : Input N) where
  known : Finset (Fin N × Fin N)
  predicted : PredictedEdges G
  leftover : PredictedEdges G
  finished : Bool
  deriving DecidableEq

noncomputable instance {N : ℕ} {G : Input N} : Fintype (ReduceOutput G) :=
  Fintype.ofEquiv (Finset (Fin N × Fin N) × PredictedEdges G × PredictedEdges G × Bool)
    ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩,
      fun s => (s.known, s.predicted, s.leftover, s.finished), by intro x; rfl, by intro s; rfl⟩

def reduceAbort {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (Q : Finset (Fin N × Fin N)) : ReduceOutput G :=
  ⟨Q, restrictPredicted entry ∅, entry, false⟩

def reduceAssemble {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (s : BucketSweepState N (BucketIndex N)) : ReduceOutput G :=
  ⟨s.known, restrictPredicted entry (bucketUnion (fun i j => (sweepFamily s i j).core)),
    restrictPredicted entry (bucketUnion (fun i j => (sweepFamily s i j).discarded)), true⟩

def reduceAfterLearner {N : ℕ} {G : Input N} (entry : PredictedEdges G) (accuracy : ℕ)
    (s : LocalState N entry.arcs.card (localMistakeCap N)) : QueryProgram G (ReduceOutput G) :=
  match s.status with
  | .finished p => (allBucketsProgram (relabelled entry p) accuracy s.known).map
      (reduceAssemble (relabelled entry p))
  | _ => .ret (reduceAbort entry s.known)

def reduceProgram {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (accuracy : ℕ) (Q : Finset (Fin N × Fin N)) : QueryProgram G (ReduceOutput G) :=
  (graphPredictProgram entry (learnerParameter N entry.arcs.card) accuracy Q).bind
    (reduceAfterLearner entry accuracy)

/-- Truth and coverage hold separately from statistical accuracy or halving. -/
def ReduceValid {N : ℕ} {G : Input N} (entry : PredictedEdges G) (h : HiddenOrder G)
    (out : ReduceOutput G) : Prop :=
  Compatible out.known h.rank ∧
  (∀ u v, underlyingEdges out.predicted.arcs u v → underlyingEdges entry.arcs u v) ∧
  (∀ u v, underlyingEdges out.leftover.arcs u v → underlyingEdges entry.arcs u v) ∧
  (∀ e ∈ entry.arcs, underlyingEdges out.predicted.arcs e.1 e.2 ∨
    underlyingEdges out.leftover.arcs e.1 e.2 ∨ underlyingEdges out.known e.1 e.2)

def ReduceGood {N : ℕ} {G : Input N} (entry : PredictedEdges G) (h : HiddenOrder G)
    (out : ReduceOutput G) : Prop :=
  ReduceValid entry h out ∧ out.finished = true ∧
  (arcErrors h out.predicted.arcs).card ≤ N ∧ 2 * out.leftover.arcs.card ≤ entry.arcs.card

noncomputable def reduceFailure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (h : HiddenOrder G) : Finset (ReduceOutput G) := by
  classical
  exact univ.filter (fun s => ¬ReduceGood entry h s)

end GeneralizedSorting
