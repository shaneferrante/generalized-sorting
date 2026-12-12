import GeneralizedSorting.LocalStepAccuracy

/-! Full probability and request guarantee for the actual capped local learner.
No predictor/test oracle or independence between adaptive iterations is assumed.
Machine-operation costs remain a separate final-theorem obligation.
-/

namespace GeneralizedSorting

theorem kernelWalk_evolving_event_bound {σ : Type*} [Fintype σ] [DecidableEq σ]
    (K : σ → PMF σ) (A : ℕ → Finset σ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hstep : ∀ i s, s ∉ A i → eventProbability (K s) (A (i + 1)) ≤ δ)
    (s : σ) (hstart : s ∉ A 0) (steps : ℕ) :
    eventProbability (kernelWalk K steps s) (A steps) ≤ (steps : ℝ) * δ := by
  induction steps with
  | zero => simp [kernelWalk, eventProbability, finiteExpect_pure, hstart]
  | succ steps ih =>
    have hp : ∀ x, eventProbability (K x) (A (steps + 1)) ≤
        (if x ∈ A steps then 1 else 0) + δ := by
      intro x
      by_cases hx : x ∈ A steps
      · simp only [hx, if_true]
        exact (eventProbability_le_one _ _).trans (by linarith)
      · simpa [hx] using hstep steps x hx
    rw [kernelWalk, eventProbability, finiteExpect_bind]
    have hm := finiteExpect_mono (kernelWalk K steps s) hp
    rw [finiteExpect_add, finiteExpect_const] at hm
    change _ ≤ eventProbability (kernelWalk K steps s) (A steps) + δ at hm
    change finiteExpect (kernelWalk K steps s) (fun a => eventProbability (K a) (A (steps + 1))) ≤ _
    push_cast
    linarith

theorem localIterate_law {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (r confidence : ℕ) (oracle : Query G → Bool)
    (fuel : ℕ) (s : LocalState N m H) :
    (localIterate edgeAt rows r confidence fuel s).law oracle =
      kernelWalk (fun state => (localStep edgeAt rows r confidence state).law oracle) fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [localIterate, QueryProgram.law_bind, kernelWalk_succ_first]
    simp_rw [ih]

theorem localIterate_failure {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r confidence : ℕ)
    (hr : 0 < r) (hc : 0 < confidence) (s : LocalState N m H)
    (hg : LocalGood edgeAt rows h r 0 s) (fuel : ℕ) :
    eventProbability ((localIterate edgeAt rows r confidence fuel s).law (fun q => q.answer h))
      (localBadStates edgeAt rows h r fuel) ≤ 2 * (fuel : ℝ) / confidence := by
  classical
  rw [localIterate_law]
  have ht := kernelWalk_evolving_event_bound
    (fun state : LocalState N m H => (localStep edgeAt rows r confidence state).law (fun q => q.answer h))
    (localBadStates edgeAt rows h r) (2 / (confidence : ℝ)) (by positivity) (by
      intro i state hstate
      have hgood : LocalGood edgeAt rows h r i state := by simpa [localBadStates] using hstate
      exact localStep_failure edgeAt rows h r confidence i hr hc state hgood)
    s (by simpa [localBadStates] using hg) fuel
  convert ht using 1; ring

noncomputable def localFailureEvent {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r : ℕ) : Finset (LocalState N m H) := by
  classical
  exact Finset.univ.filter (fun s => ¬LocalSuccess edgeAt rows h r s)

theorem localLearnerProgram_failure {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r confidence : ℕ)
    (hr : 0 < r) (hc : 0 < confidence) (Q : Finset (Fin N × Fin N)) (hQ : Compatible Q h.rank) :
    eventProbability ((localLearnerProgram edgeAt rows r confidence (localMistakeCap N) Q).law
      (fun q => q.answer h)) (localFailureEvent edgeAt rows h r) ≤
      2 * (N + localMistakeCap N + 1 : ℕ) / (confidence : ℝ) := by
  classical
  rw [localLearnerProgram, QueryProgram.law_map]
  have hle := eventProbability_map_bad_le
    ((localIterate edgeAt rows r confidence (N + localMistakeCap N + 1) (localInitial Q)).law
      (fun q => q.answer h)) localFinalize (localFailureEvent edgeAt rows h r)
    (localBadStates edgeAt rows h r (N + localMistakeCap N + 1)) (by
      intro s _ hs
      have hg : LocalGood edgeAt rows h r (N + localMistakeCap N + 1) s := by
        simpa [localBadStates] using hs
      simpa [localFailureEvent] using localGood_finalized edgeAt rows h r s hg)
  exact hle.trans (localIterate_failure edgeAt rows h r confidence hr hc (localInitial Q)
    (localInitial_good edgeAt rows h r Q hQ) _)

def localConfidence (N accuracy : ℕ) : ℕ := 2 * (N + localMistakeCap N + 1) * accuracy

def localPredictProgram {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (r accuracy : ℕ) (Q : Finset (Fin N × Fin N)) :
    QueryProgram G (LocalState N m (localMistakeCap N)) :=
  localLearnerProgram edgeAt rows r (localConfidence N accuracy) (localMistakeCap N) Q

theorem localPredictProgram_failure {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r accuracy : ℕ)
    (hr : 0 < r) (ha : 0 < accuracy) (Q : Finset (Fin N × Fin N)) (hQ : Compatible Q h.rank) :
    eventProbability ((localPredictProgram edgeAt rows r accuracy Q).law (fun q => q.answer h))
      (localFailureEvent edgeAt rows h r) ≤ (accuracy : ℝ)⁻¹ := by
  have hc : 0 < localConfidence N accuracy := by unfold localConfidence; positivity
  have h := localLearnerProgram_failure edgeAt rows h r (localConfidence N accuracy) hr hc Q hQ
  apply h.trans_eq
  have hN : (0 : ℝ) < (N + localMistakeCap N + 1 : ℕ) := by positivity
  have haR : (0 : ℝ) < accuracy := by exact_mod_cast ha
  simp only [localConfidence, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem localPredictProgram_queries {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (r accuracy : ℕ) (hr : 0 < r) (Q : Finset (Fin N × Fin N)) :
    (localPredictProgram edgeAt rows r accuracy Q).queryCount ≤
      (N + localMistakeCap N + 1) * (6 * r * Nat.clog 2 (localConfidence N accuracy)) :=
  localLearnerProgram_queries edgeAt rows r _ _ hr Q

theorem localPredictProgram_bits {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (r accuracy : ℕ) (hr : 0 < r) (Q : Finset (Fin N × Fin N)) :
    (localPredictProgram edgeAt rows r accuracy Q).bitCount ≤
      (N + localMistakeCap N + 1) * localStepBitBound N m r (localConfidence N accuracy) :=
  localLearnerProgram_bits edgeAt rows r _ _ hr Q

end GeneralizedSorting
