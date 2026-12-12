import GeneralizedSorting.AdaptiveSampling

/-! Composition of the actual predictor under arbitrary adaptive knowledge
updates. The state carries only public arcs and an erased consistency proof.
This does not yet supply the sorting algorithm's update rule or its cost.
-/

namespace GeneralizedSorting

abbrev KnowledgeState (N : ℕ) :=
  {Q : Finset (Fin N × Fin N) // Nonempty (Extension Q)}

noncomputable instance (N : ℕ) : Fintype (KnowledgeState N) := Fintype.ofFinite _

def knowledgePredictionProgram {N : ℕ} (s : KnowledgeState N) (confidence : ℕ) :
    BitProgram (PairPrediction N) :=
  letI : Nonempty (Extension s.val) := s.property
  zeroQueryPredictionProgram s.val confidence

noncomputable def predictionBad {N : ℕ} (s : KnowledgeState N) (prediction : PairPrediction N) : Bool := by
  classical
  letI : Nonempty (Extension s.val) := s.property
  exact decide (¬BalancedPrediction s.val prediction)

def adaptivePredictionProgram {N : ℕ} (confidence : ℕ)
    (update : KnowledgeState N → PairPrediction N → KnowledgeState N)
    (steps : ℕ) (s : KnowledgeState N) : BitProgram (KnowledgeState N) :=
  adaptiveProgram (fun s => knowledgePredictionProgram s confidence) update steps s

theorem adaptivePrediction_program_marginal {N : ℕ} (confidence : ℕ)
    (update : KnowledgeState N → PairPrediction N → KnowledgeState N)
    (steps : ℕ) (s : KnowledgeState N) :
    (kernelWalk (trackedKernel (fun s => (knowledgePredictionProgram s confidence).law)
      update predictionBad) steps (s, false)).map Prod.fst =
      (adaptivePredictionProgram confidence update steps s).law := by
  rw [trackedWalk_marginal, adaptivePredictionProgram, adaptiveProgram_law]

theorem adaptivePrediction_failure {N : ℕ} (confidence : ℕ) (hc : 0 < confidence)
    (update : KnowledgeState N → PairPrediction N → KnowledgeState N)
    (steps : ℕ) (s : KnowledgeState N) :
    eventProbability (kernelWalk
      (trackedKernel (fun s => (knowledgePredictionProgram s confidence).law) update predictionBad)
      steps (s, false)) (flagEvent (KnowledgeState N)) ≤ (steps : ℝ) / confidence := by
  classical
  have h := trackedWalk_failure
    (fun s : KnowledgeState N => (knowledgePredictionProgram s confidence).law)
    update predictionBad (confidence : ℝ)⁻¹ (by positivity) (by
      intro state
      letI : Nonempty (Extension state.val) := state.property
      simpa [knowledgePredictionProgram, predictionBad, predictionFailure] using
        zeroQueryPredictionProgram_failure state.val confidence hc) steps s
  simpa [div_eq_mul_inv] using h

theorem adaptivePrediction_bits {N : ℕ} (confidence : ℕ)
    (update : KnowledgeState N → PairPrediction N → KnowledgeState N)
    (steps : ℕ) (s : KnowledgeState N) :
    (adaptivePredictionProgram confidence update steps s).bitCount ≤
      1048576 * steps * confidence * N ^ 15 := by
  have h := adaptiveProgram_bits
    (fun s : KnowledgeState N => knowledgePredictionProgram s confidence) update
    (1048576 * confidence * N ^ 15) (by
      intro state
      letI : Nonempty (Extension state.val) := state.property
      exact zeroQueryPredictionProgram_bits state.val confidence) steps s
  apply h.trans_eq
  ring

end GeneralizedSorting
