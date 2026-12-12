import GeneralizedSorting.BucketFamily
import GeneralizedSorting.GraphPrediction

/-! Actual sequential execution of a public list of bucket jobs, sharing every
true answer and retaining each result. The probability proof permits arbitrary
adaptive knowledge accumulated by earlier jobs.
-/

namespace GeneralizedSorting

open Finset

structure BucketSweepState (N : ℕ) (α : Type*) where
  known : Finset (Fin N × Fin N)
  outputs : α → BucketState N

variable {α : Type*} [Fintype α] [DecidableEq α]

instance {N : ℕ} : Fintype (BucketSweepState N α) :=
  Fintype.ofEquiv (Finset (Fin N × Fin N) × (α → BucketState N))
    ⟨fun x => ⟨x.1, x.2⟩, fun s => (s.known, s.outputs), by intro x; rfl, by intro s; rfl⟩

instance {N : ℕ} : DecidableEq (BucketSweepState N α) := fun s t =>
  decidable_of_iff (s.known = t.known ∧ s.outputs = t.outputs) (by cases s; cases t; simp)

def sweepInitial {N : ℕ} (Q : Finset (Fin N × Fin N)) : BucketSweepState N α :=
  ⟨Q, fun _ => bucketInitial ∅ ∅⟩

def sweepAccept {N : ℕ} (s : BucketSweepState N α) (i : α) (out : BucketState N) : BucketSweepState N α :=
  ⟨out.known, Function.update s.outputs i out⟩

def bucketSweepRun {N : ℕ} {G : Input N} (entry : PredictedEdges G) (jobs : α → ℕ × ℕ)
    (accuracy : ℕ) : List α → BucketSweepState N α → QueryProgram G (BucketSweepState N α)
  | [], s => .ret s
  | i :: rest, s =>
    (degreeProcessBucket entry (edgeBucket entry.arcs (jobs i).1 (jobs i).2) s.known
      (jobs i).1 (jobs i).2 accuracy).bind (fun out => bucketSweepRun entry jobs accuracy rest (sweepAccept s i out))

def SweepGood {N : ℕ} {G : Input N} (entry : PredictedEdges G) (jobs : α → ℕ × ℕ)
    (h : HiddenOrder G) (done : Finset α) (s : BucketSweepState N α) : Prop :=
  Compatible s.known h.rank ∧ ∀ i ∈ done,
    BucketSuccess h (edgeBucket entry.arcs (jobs i).1 (jobs i).2)
      (bucketThreshold N entry.arcs.card (jobs i).1 (jobs i).2)
      (2 * (2 ^ (jobs i).1 + 2 ^ (jobs i).2)) (s.outputs i)

noncomputable def sweepBadStates {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (jobs : α → ℕ × ℕ) (h : HiddenOrder G) (done : Finset α) : Finset (BucketSweepState N α) := by
  classical
  exact univ.filter (fun s => ¬SweepGood entry jobs h done s)

omit [Fintype α] in
theorem sweepAccept_good {N : ℕ} {G : Input N} (entry : PredictedEdges G) (jobs : α → ℕ × ℕ)
    (h : HiddenOrder G) (done : Finset α) (s : BucketSweepState N α) (hs : SweepGood entry jobs h done s)
    (i : α) (out : BucketState N)
    (hout : BucketSuccess h (edgeBucket entry.arcs (jobs i).1 (jobs i).2)
      (bucketThreshold N entry.arcs.card (jobs i).1 (jobs i).2)
      (2 * (2 ^ (jobs i).1 + 2 ^ (jobs i).2)) out) :
    SweepGood entry jobs h (insert i done) (sweepAccept s i out) := by
  refine ⟨hout.1.known, ?_⟩
  intro j hj
  by_cases hji : j = i
  · subst j
    simpa [sweepAccept] using hout
  · have hmem := (mem_insert.mp hj).resolve_left hji
    simpa [sweepAccept, Function.update_of_ne hji] using hs.2 j hmem

theorem sweepAccept_failure {N : ℕ} {G : Input N} (entry : PredictedEdges G) (jobs : α → ℕ × ℕ)
    (h : HiddenOrder G) (done : Finset α) (s : BucketSweepState N α) (hs : SweepGood entry jobs h done s)
    (i : α) (accuracy : ℕ) (hn : 0 < N) (hm : 0 < entry.arcs.card) (ha : 0 < accuracy)
    (hacc : RowAccurate h entry.arcs (learnerParameter N entry.arcs.card)) :
    eventProbability (((degreeProcessBucket entry (edgeBucket entry.arcs (jobs i).1 (jobs i).2) s.known
      (jobs i).1 (jobs i).2 accuracy).law (fun q => q.answer h)).map (sweepAccept s i))
      (sweepBadStates entry jobs h (insert i done)) ≤ (accuracy : ℝ)⁻¹ := by
  classical
  apply (eventProbability_map_bad_le _ _ _
    (bucketFailureEvent h (edgeBucket entry.arcs (jobs i).1 (jobs i).2)
      (bucketThreshold N entry.arcs.card (jobs i).1 (jobs i).2)
      (2 * (2 ^ (jobs i).1 + 2 ^ (jobs i).2))) ?_).trans
    (degreeProcessBucket_failure entry _ s.known _ _ accuracy h hn hm ha hacc (Subset.refl _) hs.1)
  intro out _ hgood
  have hg : BucketSuccess h (edgeBucket entry.arcs (jobs i).1 (jobs i).2)
      (bucketThreshold N entry.arcs.card (jobs i).1 (jobs i).2)
      (2 * (2 ^ (jobs i).1 + 2 ^ (jobs i).2)) out := by simpa [bucketFailureEvent] using hgood
  simpa [sweepBadStates] using sweepAccept_good entry jobs h done s hs i out hg

theorem bucketSweepRun_failure {N : ℕ} {G : Input N} (entry : PredictedEdges G) (jobs : α → ℕ × ℕ)
    (h : HiddenOrder G) (done : Finset α) (s : BucketSweepState N α) (hs : SweepGood entry jobs h done s)
    (indices : List α) (accuracy : ℕ) (hn : 0 < N) (hm : 0 < entry.arcs.card) (ha : 0 < accuracy)
    (hacc : RowAccurate h entry.arcs (learnerParameter N entry.arcs.card)) :
    eventProbability ((bucketSweepRun entry jobs accuracy indices s).law (fun q => q.answer h))
      (sweepBadStates entry jobs h (done ∪ indices.toFinset)) ≤ (indices.length : ℝ) / accuracy := by
  classical
  induction indices generalizing done s with
  | nil => simp [bucketSweepRun, QueryProgram.law, eventProbability, finiteExpect_pure, sweepBadStates, hs]
  | cons i rest ih =>
    let p := (degreeProcessBucket entry (edgeBucket entry.arcs (jobs i).1 (jobs i).2) s.known
      (jobs i).1 (jobs i).2 accuracy).law (fun q => q.answer h)
    have hsets : done ∪ (i :: rest).toFinset = insert i done ∪ rest.toFinset := by
      ext x; simp
    rw [bucketSweepRun, QueryProgram.law_bind, hsets, eventProbability, finiteExpect_bind]
    have hpoint : ∀ out : BucketState N,
        eventProbability ((bucketSweepRun entry jobs accuracy rest (sweepAccept s i out)).law (fun q => q.answer h))
          (sweepBadStates entry jobs h (insert i done ∪ rest.toFinset)) ≤
        (if sweepAccept s i out ∈ sweepBadStates entry jobs h (insert i done) then 1 else 0) +
          (rest.length : ℝ) / accuracy := by
      intro out
      by_cases hb : sweepAccept s i out ∈ sweepBadStates entry jobs h (insert i done)
      · simp only [hb, if_true]
        exact (eventProbability_le_one _ _).trans (le_add_of_nonneg_right (by positivity))
      · have hg : SweepGood entry jobs h (insert i done) (sweepAccept s i out) := by
          simpa [sweepBadStates] using hb
        simpa [hb] using ih (insert i done) (sweepAccept s i out) hg
    have hbound := finiteExpect_mono p hpoint
    rw [finiteExpect_add, finiteExpect_const] at hbound
    have hfirst := sweepAccept_failure entry jobs h done s hs i accuracy hn hm ha hacc
    rw [eventProbability, finiteExpect_map] at hfirst
    change finiteExpect p (fun out => eventProbability _ _) ≤ _
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_div, one_div]
    exact hbound.trans (by simpa [add_comm] using add_le_add_right hfirst ((rest.length : ℝ) / accuracy))

omit [Fintype α] in
theorem bucketSweepRun_queries {N : ℕ} {G : Input N} (entry : PredictedEdges G) (jobs : α → ℕ × ℕ)
    (C : ℕ) (indices : List α) (s : BucketSweepState N α) :
    (bucketSweepRun entry jobs ((N + 1) ^ C) indices s).queryCount ≤
      (indices.map (fun i =>
        (2 * (edgeBucket entry.arcs (jobs i).1 (jobs i).2).card /
          bucketThreshold N entry.arcs.card (jobs i).1 (jobs i).2 + 1) *
        (2 ^ (jobs i).1 + 2 ^ (jobs i).2) * (2 * (C + 3) * Nat.clog 2 (N + 1) + 1))).sum := by
  induction indices generalizing s with
  | nil => simp [bucketSweepRun, QueryProgram.queryCount]
  | cons i rest ih =>
    have hb := (degreeProcessBucket entry (edgeBucket entry.arcs (jobs i).1 (jobs i).2) s.known
      (jobs i).1 (jobs i).2 ((N + 1) ^ C)).bind_queries_le
      (fun out => bucketSweepRun entry jobs ((N + 1) ^ C) rest (sweepAccept s i out)) _ (fun _ => ih _)
    have hc := degreeProcessBucket_log_queries entry (edgeBucket entry.arcs (jobs i).1 (jobs i).2) s.known (jobs i).1 (jobs i).2 C
    change (QueryProgram.bind _ _).queryCount ≤ _
    simp only [List.map_cons, List.sum_cons]
    omega


def SweepStoredKnown {N : ℕ} (s : BucketSweepState N α) : Prop :=
  ∀ i, (s.outputs i).known ⊆ s.known

omit [Fintype α] [DecidableEq α] in
theorem sweepInitial_stored {N : ℕ} (Q : Finset (Fin N × Fin N)) :
    SweepStoredKnown (sweepInitial (α := α) Q) := by
  intro i
  exact empty_subset _

omit [Fintype α] in
theorem sweepAccept_stored {N : ℕ} (s : BucketSweepState N α) (hs : SweepStoredKnown s)
    (i : α) (out : BucketState N) (hext : s.known ⊆ out.known) :
    SweepStoredKnown (sweepAccept s i out) := by
  intro j
  by_cases hji : j = i
  · subst j; simp [sweepAccept]
  · simpa [sweepAccept, Function.update_of_ne hji] using (hs j).trans hext

omit [Fintype α] in
theorem bucketSweepRun_support {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (jobs : α → ℕ × ℕ) (accuracy : ℕ) (indices : List α) (h : HiddenOrder G)
    (s : BucketSweepState N α) (hQ : Compatible s.known h.rank) (hs : SweepStoredKnown s)
    (out : BucketSweepState N α)
    (ho : out ∈ ((bucketSweepRun entry jobs accuracy indices s).law (fun q => q.answer h)).support) :
    s.known ⊆ out.known ∧ Compatible out.known h.rank ∧ SweepStoredKnown out := by
  induction indices generalizing s out with
  | nil =>
    simp only [bucketSweepRun, QueryProgram.law, PMF.mem_support_pure_iff] at ho
    subst out
    exact ⟨Subset.rfl, hQ, hs⟩
  | cons i rest ih =>
    rw [bucketSweepRun, QueryProgram.law_bind] at ho
    obtain ⟨mid, hm, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    have hmid := processBucketProgram_support_invariant entry
      (edgeBucket entry.arcs (jobs i).1 (jobs i).2) s.known _ _ _ _ _ h hQ mid hm
    have hout := ih (sweepAccept s i mid) hmid.2.known
      (sweepAccept_stored s hs i mid hmid.1) out ho
    exact ⟨hmid.1.trans hout.1, hout.2⟩

end GeneralizedSorting
