import GeneralizedSorting.LearningProgram

namespace GeneralizedSorting

open Finset

theorem learningAfterRounds_failure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (M accuracy fuel : ℕ) (s : ReduceOutput G) (h : HiddenOrder G)
    (hs : ReductionGood entry h M fuel s) (hn : 0 < N) (ha : 0 < accuracy) :
    eventProbability ((learningAfterRounds M accuracy s).law (fun q => q.answer h))
      (learningFailure entry h M fuel) ≤ (accuracy : ℝ)⁻¹ := by
  classical
  have hc : s.finished = true ∧ s.leftover.arcs.card ≤ M := ⟨hs.2.1, hs.2.2.1⟩
  rw [learningAfterRounds, if_pos hc, QueryProgram.law_map]
  apply (eventProbability_map_bad_le _ _ _ (terminalFailure s.leftover h) ?_).trans
    (terminalProgram_failure s.leftover accuracy s.known h hs.1.1 hn ha)
  intro last hl hg
  have ht : TerminalGood s.leftover h last := by simpa [terminalFailure] using hg
  have hQ := (terminalProgram_support s.leftover accuracy s.known h hs.1.1 last hl).1
  simpa [learningFailure] using terminal_join_good entry h M fuel s last hs ht hQ

theorem learningProgram_failure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (M accuracy fuel : ℕ) (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G)
    (hQ : Compatible Q h.rank) (hn : 0 < N) (ha : 0 < accuracy)
    (hdense : 16 * (N : ℝ) * Real.sqrt (((degreeIndices N).card : ℝ) * N) ≤ M)
    (hcap : entry.arcs.card ≤ 2 ^ fuel * M) :
    eventProbability ((learningProgram M accuracy fuel entry Q).law (fun q => q.answer h))
      (learningFailure entry h M fuel) ≤
      (fuel * (1 + ((degreeIndices N).card : ℝ) ^ 2) + 1) / accuracy := by
  classical
  let p := (reduceRounds M accuracy fuel entry Q).law (fun q => q.answer h)
  let B := reductionFailure entry h M fuel
  have hp : ∀ s, eventProbability ((learningAfterRounds M accuracy s).law (fun q => q.answer h))
      (learningFailure entry h M fuel) ≤ (if s ∈ B then 1 else 0) + (accuracy : ℝ)⁻¹ := by
    intro s
    by_cases hb : s ∈ B
    · simp only [hb, if_true]
      exact (eventProbability_le_one _ _).trans (le_add_of_nonneg_right (by positivity))
    · have hg : ReductionGood entry h M fuel s := by simpa [B, reductionFailure] using hb
      simpa [hb] using learningAfterRounds_failure entry M accuracy fuel s h hg hn ha
  have hbound := finiteExpect_mono p hp
  rw [finiteExpect_add, finiteExpect_const] at hbound
  have hfirst := reduceRounds_failure M accuracy fuel entry Q h hQ hn ha hdense hcap
  rw [learningProgram, QueryProgram.law_bind, eventProbability, finiteExpect_bind]
  change finiteExpect p (fun s => eventProbability _ _) ≤ _
  apply hbound.trans
  apply (add_le_add_right hfirst ((accuracy : ℝ)⁻¹)).trans_eq
  ring

theorem learningAfterRounds_queries {N : ℕ} {G : Input N} (M C : ℕ) (s : ReduceOutput G)
    (hn : 0 < N) :
    ((learningAfterRounds M ((N + 1) ^ C) s).queryCount : ℝ) ≤
      60 * (C + 6) * (Real.sqrt ((terminalScale N : ℝ) * M) + terminalScale N) := by
  unfold learningAfterRounds
  split_ifs with hc
  · have hmap : (((terminalProgram s.leftover ((N + 1) ^ C) s.known).map (reduceJoin s)).queryCount : ℝ) ≤
        ((terminalProgram s.leftover ((N + 1) ^ C) s.known).queryCount : ℝ) := by
      exact_mod_cast QueryProgram.map_queries_le _ _
    apply hmap.trans ((terminalProgram_queries s.leftover C s.known hn).trans _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add_right
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast hc.2) (by positivity))
  · simp only [QueryProgram.queryCount, Nat.cast_zero]; positivity

theorem learningProgram_queries {N : ℕ} {G : Input N} (M C fuel : ℕ)
    (entry : PredictedEdges G) (Q : Finset (Fin N × Fin N)) (hn : 0 < N) (hM : 0 < M) :
    ((learningProgram M ((N + 1) ^ C) fuel entry Q).queryCount : ℝ) ≤
      2 * (reductionQueryScale N C : ℝ) / M +
        60 * (C + 6) * (Real.sqrt ((terminalScale N : ℝ) * M) + terminalScale N) := by
  have hb := QueryProgram.bind_queries_real (reduceRounds M ((N + 1) ^ C) fuel entry Q)
    (learningAfterRounds M ((N + 1) ^ C)) _ (fun s => learningAfterRounds_queries M C s hn)
  exact hb.trans (add_le_add_right (reduceRounds_queries M C fuel entry Q hn hM) _)

end GeneralizedSorting
