import GeneralizedSorting.LocalTestAccuracy

/-! Unconditional one-step accuracy of the implemented learner: one allowance
for the actual predictor and one for the subsequent fixed-domain test.
-/

namespace GeneralizedSorting

theorem localAfterPrediction_failure {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r confidence step : ℕ)
    (hr : 0 < r) (hc : 0 < confidence) (s : LocalState N m H)
    (hg : LocalGood edgeAt rows h r step s) (hs : s.status = .running)
    (p : PairPrediction N) [Nonempty (Extension s.known)] (hp : BalancedPrediction s.known p) :
    eventProbability ((localAfterPrediction edgeAt rows r confidence s (some p)).law
      (fun q => q.answer h)) (localBadStates edgeAt rows h r (step + 1)) ≤ (confidence : ℝ)⁻¹ := by
  classical
  unfold localAfterPrediction
  dsimp only
  split_ifs with hrow
  · exact localReference_failure edgeAt rows h r confidence step hr hc s hg hs hrow p hp
  · cases hv : findBadRow rows s.reference (fun i => p (edgeAt i).tail (edgeAt i).head) r with
    | none =>
      have hg' := localGood_finish edgeAt rows h r step s hg hrow p hv
      simp [QueryProgram.law, eventProbability, finiteExpect_pure, localBadStates, hg']
    | some v =>
      exact localReconcile_failure edgeAt rows h r confidence step hr hc s hg hs hrow p hp v hv

theorem localGood_terminal {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r step : ℕ) (s : LocalState N m H)
    (hg : LocalGood edgeAt rows h r step s) (hs : s.status ≠ .running) :
    LocalGood edgeAt rows h r (step + 1) s := by
  refine ⟨hg.known, hg.reference, hg.potential, ?_⟩
  have hc := hg.status
  cases he : s.status <;> simp_all

theorem localStep_failure {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r confidence step : ℕ)
    (hr : 0 < r) (hc : 0 < confidence) (s : LocalState N m H)
    (hg : LocalGood edgeAt rows h r step s) :
    eventProbability ((localStep edgeAt rows r confidence s).law (fun q => q.answer h))
      (localBadStates edgeAt rows h r (step + 1)) ≤ 2 / (confidence : ℝ) := by
  classical
  haveI : Nonempty (Extension s.known) := ⟨⟨h.rank, hg.known⟩⟩
  have hzero : (0 : ℝ) ≤ (confidence : ℝ)⁻¹ := by positivity
  cases hs : s.status with
  | failed => have hf := hg.status; simp [hs] at hf
  | finished p =>
    have hg' := localGood_terminal edgeAt rows h r step s hg (by simp [hs])
    simp [localStep, hs, QueryProgram.law, eventProbability, finiteExpect_pure, localBadStates, hg']
    positivity
  | running =>
    have hpoint : ∀ p, eventProbability ((localAfterPrediction edgeAt rows r confidence s (some p)).law
        (fun q => q.answer h)) (localBadStates edgeAt rows h r (step + 1)) ≤
        (confidence : ℝ)⁻¹ + (if p ∈ predictionFailure s.known then 1 else 0) := by
      intro p
      by_cases hb : p ∈ predictionFailure s.known
      · simp only [hb, if_true]
        exact (eventProbability_le_one _ _).trans (by linarith)
      · have hp : BalancedPrediction s.known p := by simpa [predictionFailure] using hb
        simpa [hb] using localAfterPrediction_failure edgeAt rows h r confidence step hr hc s hg hs p hp
    rw [localStep, hs, QueryProgram.law_bind, QueryProgram.fromBits_law,
      safePredictionProgram_valid, BitProgram.law_map, PMF.bind_map,
      eventProbability, finiteExpect_bind]
    have hmean := finiteExpect_mono (zeroQueryPredictionProgram s.known confidence).law hpoint
    rw [finiteExpect_add, finiteExpect_const] at hmean
    have hp := zeroQueryPredictionProgram_failure s.known confidence hc
    change finiteExpect (zeroQueryPredictionProgram s.known confidence).law
      (fun p => eventProbability ((localAfterPrediction edgeAt rows r confidence s (some p)).law
        (fun q => q.answer h)) (localBadStates edgeAt rows h r (step + 1))) ≤ _
    change _ ≤ (confidence : ℝ)⁻¹ + eventProbability
      (zeroQueryPredictionProgram s.known confidence).law (predictionFailure s.known) at hmean
    linarith [show 2 / (confidence : ℝ) = (confidence : ℝ)⁻¹ + (confidence : ℝ)⁻¹ by ring]

end GeneralizedSorting
