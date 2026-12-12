import GeneralizedSorting.TerminalParameter

namespace GeneralizedSorting

open Finset

def terminalAfterLearner {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (s : LocalState N entry.arcs.card (localMistakeCap N)) : ReduceOutput G :=
  match s.status with
  | .finished p => ⟨s.known, relabelled entry p, restrictPredicted entry ∅, true⟩
  | _ => reduceAbort entry s.known

def terminalProgram {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (accuracy : ℕ) (Q : Finset (Fin N × Fin N)) : QueryProgram G (ReduceOutput G) :=
  (graphPredictProgram entry (terminalParameter N entry.arcs.card) accuracy Q).map (terminalAfterLearner entry)

def TerminalGood {N : ℕ} {G : Input N} (entry : PredictedEdges G) (h : HiddenOrder G)
    (out : ReduceOutput G) : Prop :=
  ReduceValid entry h out ∧ out.finished = true ∧ out.leftover.arcs = ∅ ∧
    ((arcErrors h out.predicted.arcs).card : ℝ) ≤ Real.sqrt ((terminalScale N : ℝ) * entry.arcs.card)

noncomputable def terminalFailure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (h : HiddenOrder G) : Finset (ReduceOutput G) := by
  classical
  exact univ.filter (fun s => ¬TerminalGood entry h s)

theorem terminalAfterLearner_valid {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (s : LocalState N entry.arcs.card (localMistakeCap N)) (h : HiddenOrder G)
    (hQ : Compatible s.known h.rank) : ReduceValid entry h (terminalAfterLearner entry s) := by
  unfold terminalAfterLearner
  cases s.status with
  | running => exact reduceAbort_valid entry s.known h hQ
  | failed => exact reduceAbort_valid entry s.known h hQ
  | finished p =>
    refine ⟨hQ, ?_, ?_, ?_⟩
    · intro u v he; exact (relabelled_underlying entry p u v).mp he
    · intro u v he; exact underlyingEdges_mono inter_subset_left he
    · intro e he
      exact Or.inl ((relabelled_underlying entry p e.1 e.2).mpr (Or.inl he))

theorem terminalAfterLearner_known {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (s : LocalState N entry.arcs.card (localMistakeCap N)) :
    (terminalAfterLearner entry s).known = s.known := by
  unfold terminalAfterLearner; cases s.status <;> rfl

theorem terminalAfterLearner_good {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (s : LocalState N entry.arcs.card (localMistakeCap N)) (h : HiddenOrder G) (hn : 0 < N)
    (hs : GraphPredictionSuccess entry h (terminalParameter N entry.arcs.card) s) :
    TerminalGood entry h (terminalAfterLearner entry s) := by
  obtain ⟨hQ, p, hp, hacc⟩ := hs
  refine ⟨terminalAfterLearner_valid entry s h hQ, ?_, ?_, ?_⟩
  · simp [terminalAfterLearner, hp]
  · simp [terminalAfterLearner, hp, restrictPredicted]
  · have he := rowAccurate_total_errors (relabelled entry p) h _ hacc
    rw [relabelled_card] at he
    have heR : ((arcErrors h (relabelled entry p).arcs).card : ℝ) ≤
        (entry.arcs.card : ℝ) / terminalParameter N entry.arcs.card := by
      apply (le_div_iff₀ (by exact_mod_cast terminalParameter_pos N entry.arcs.card)).mpr
      simpa [mul_comm] using (show (terminalParameter N entry.arcs.card : ℝ) *
        (arcErrors h (relabelled entry p).arcs).card ≤ entry.arcs.card by exact_mod_cast he)
    simpa [terminalAfterLearner, hp] using heR.trans (terminalParameter_error entry.arcs.card hn)

theorem terminalProgram_support {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (accuracy : ℕ) (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G) (hQ : Compatible Q h.rank)
    (out : ReduceOutput G) (ho : out ∈ ((terminalProgram entry accuracy Q).law (fun q => q.answer h)).support) :
    Q ⊆ out.known ∧ ReduceValid entry h out := by
  rw [terminalProgram, QueryProgram.law_map] at ho
  obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have hk := localPredictProgram_support_known (entryQuery entry) (incidentIndices entry) h
    (terminalParameter N entry.arcs.card) accuracy Q hQ s hs
  exact ⟨by simpa [terminalAfterLearner_known] using hk.1, terminalAfterLearner_valid entry s h hk.2⟩

theorem terminalProgram_failure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (accuracy : ℕ) (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G) (hQ : Compatible Q h.rank)
    (hn : 0 < N) (ha : 0 < accuracy) :
    eventProbability ((terminalProgram entry accuracy Q).law (fun q => q.answer h))
      (terminalFailure entry h) ≤ (accuracy : ℝ)⁻¹ := by
  classical
  rw [terminalProgram, QueryProgram.law_map]
  apply (eventProbability_map_bad_le _ _ _
    (graphPredictionFailure entry h (terminalParameter N entry.arcs.card)) ?_).trans
    (graphPredictProgram_failure entry h _ accuracy (terminalParameter_pos N entry.arcs.card) ha Q hQ)
  intro s _ hs
  have hg : GraphPredictionSuccess entry h (terminalParameter N entry.arcs.card) s := by
    simpa [graphPredictionFailure] using hs
  simpa [terminalFailure] using terminalAfterLearner_good entry s h hn hg

theorem terminalProgram_queries {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (C : ℕ) (Q : Finset (Fin N × Fin N)) (hn : 0 < N) :
    ((terminalProgram entry ((N + 1) ^ C) Q).queryCount : ℝ) ≤
      60 * (C + 6) * (Real.sqrt ((terminalScale N : ℝ) * entry.arcs.card) + terminalScale N) := by
  have hmap : ((terminalProgram entry ((N + 1) ^ C) Q).queryCount : ℝ) ≤
      ((graphPredictProgram entry (terminalParameter N entry.arcs.card) ((N + 1) ^ C) Q).queryCount : ℝ) := by
    exact_mod_cast QueryProgram.map_queries_le _ _
  have hraw : ((graphPredictProgram entry (terminalParameter N entry.arcs.card) ((N + 1) ^ C) Q).queryCount : ℝ) ≤
      60 * (C + 6) * (terminalScale N : ℝ) * terminalParameter N entry.arcs.card := by
    have h := graphPredictProgram_queries entry (terminalParameter N entry.arcs.card) C hn
      (terminalParameter_pos N entry.arcs.card) Q
    have he : 60 * (C + 6) * N * terminalParameter N entry.arcs.card * Nat.clog 2 (N + 1) ^ 2 =
        60 * (C + 6) * terminalScale N * terminalParameter N entry.arcs.card := by unfold terminalScale; ring
    rw [he] at h
    exact_mod_cast h
  apply hmap.trans (hraw.trans _)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (terminalParameter_cost N entry.arcs.card)
    (show (0 : ℝ) ≤ 60 * (C + 6) by positivity)

end GeneralizedSorting
