import GeneralizedSorting.BucketProgress
import GeneralizedSorting.LocalGuarantee

/-! Frozen core-test accuracy for the actual bucket program. Every erroneous
finished prediction comes from a false clean test; adaptive composition pays at
most one confidence allowance per capped iteration.
-/

namespace GeneralizedSorting

open Finset

def bucketAfterTestOutcome {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (Du Dv : ℕ) (s : BucketState N) (tested : TestOutput N entry.arcs.card)
    (oracle : Query G → Bool) : BucketState N :=
  match tested.2 with
  | none => { s with known := tested.1, status := .finished }
  | some i =>
    let e := arcAt entry.arcs i
    if e ∈ s.core ∧ arcDegree entry.arcs e.1 ≤ Du ∧ arcDegree entry.arcs e.2 ≤ Dv then
      bucketExpanded s e (expansionOutcome entry s.core tested.1 e.1 e.2 oracle)
    else { s with known := tested.1, status := .failed }

theorem bucketAfterTest_law {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (Du Dv : ℕ) (s : BucketState N) (tested : TestOutput N entry.arcs.card)
    (oracle : Query G → Bool) :
    (bucketAfterTest entry Du Dv s tested).law oracle =
      PMF.pure (bucketAfterTestOutcome entry Du Dv s tested oracle) := by
  unfold bucketAfterTest bucketAfterTestOutcome
  cases tested.2 with
  | none => rfl
  | some i =>
    dsimp
    split_ifs
    · rw [QueryProgram.law_map, expansionProgram_law, PMF.pure_map]
    · rfl

def bucketErrorEvent {N : ℕ} {G : Input N} (h : HiddenOrder G) (R : ℕ) : Finset (BucketState N) :=
  univ.filter (fun s => s.status = .finished ∧ 2 * s.core.card < R * (arcErrors h s.core).card)

theorem bucketAfterTest_error {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (Du Dv R : ℕ) (s : BucketState N) (hs : s.status = .running)
    (tested : TestOutput N entry.arcs.card) (h : HiddenOrder G) :
    bucketAfterTestOutcome entry Du Dv s tested (fun q => q.answer h) ∈ bucketErrorEvent h R ↔
      tested.2 = none ∧ 2 * s.core.card < R * (arcErrors h s.core).card := by
  unfold bucketAfterTestOutcome
  cases hi : tested.2 with
  | none => simp [bucketErrorEvent]
  | some i =>
    dsimp
    split_ifs <;> simp [bucketErrorEvent, bucketExpanded, hs]

theorem bucketStep_error {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (initial : Finset (Fin N × Fin N)) (T R confidence Du Dv : ℕ) (h : HiddenOrder G)
    (hinit : initial ⊆ entry.arcs) (hR : 0 < R) (hc : 0 < confidence)
    (s : BucketState N) (hs : BucketInvariant h initial T s) (hacc : s ∉ bucketErrorEvent h R) :
    eventProbability ((bucketStep entry T R confidence Du Dv s).law (fun q => q.answer h))
      (bucketErrorEvent h R) ≤ (confidence : ℝ)⁻¹ := by
  unfold bucketStep
  cases hstatus : s.status with
  | failed => simp [QueryProgram.law, eventProbability, finiteExpect_pure, hacc]
  | finished => simp [QueryProgram.law, eventProbability, finiteExpect_pure, hacc]
  | running =>
    dsimp only
    split_ifs with hempty
    · simp [QueryProgram.law, eventProbability, finiteExpect_pure, bucketErrorEvent, hempty, arcErrors]
    · let peeled := bucketPeel T s
      have hpeeled : peeled.status = .running := hstatus
      have hsub : peeled.core ⊆ entry.arcs := (bucketPeel_invariant h initial T s hs).core.trans hinit
      have hne : 0 < peeled.core.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hempty)
      rw [QueryProgram.law_bind, eventProbability, finiteExpect_bind]
      simp_rw [bucketAfterTest_law, finiteExpect_pure]
      by_cases hbad : 2 * peeled.core.card < R * (arcErrors h peeled.core).card
      · have hformula : (fun tested : TestOutput N entry.arcs.card =>
            if bucketAfterTestOutcome entry Du Dv peeled tested (fun q => q.answer h) ∈ bucketErrorEvent h R then (1 : ℝ) else 0) =
          (fun tested => if tested ∈ cleanTestEvent N entry.arcs.card then 1 else 0) := by
          funext tested
          simp only [bucketAfterTest_error entry Du Dv R peeled hpeeled tested h, hbad, and_true,
            cleanTestEvent, mem_filter, mem_univ, true_and]
        change finiteExpect _ (fun tested => if bucketAfterTestOutcome entry Du Dv peeled tested _ ∈ bucketErrorEvent h R then 1 else 0) ≤ _
        rw [hformula]
        exact arcTest_miss entry peeled.core peeled.known R confidence h hsub hne hR hc hbad.le
      · have hformula : (fun tested : TestOutput N entry.arcs.card =>
            if bucketAfterTestOutcome entry Du Dv peeled tested (fun q => q.answer h) ∈ bucketErrorEvent h R then (1 : ℝ) else 0) =
          (fun _ => 0) := by
          funext tested
          simp [bucketAfterTest_error entry Du Dv R peeled hpeeled tested h, hbad]
        change finiteExpect _ (fun tested => if bucketAfterTestOutcome entry Du Dv peeled tested _ ∈ bucketErrorEvent h R then 1 else 0) ≤ _
        rw [hformula, finiteExpect_const]
        positivity

noncomputable def bucketBadStates {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (initial : Finset (Fin N × Fin N)) (T R : ℕ) : Finset (BucketState N) := by
  classical
  exact univ.filter (fun s => ¬BucketInvariant h initial T s ∨ s ∈ bucketErrorEvent h R)

theorem bucketStep_bad {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (initial : Finset (Fin N × Fin N)) (T R confidence Du Dv : ℕ) (h : HiddenOrder G)
    (hinit : initial ⊆ entry.arcs) (hR : 0 < R) (hc : 0 < confidence)
    (s : BucketState N) (hs : s ∉ bucketBadStates h initial T R) :
    eventProbability ((bucketStep entry T R confidence Du Dv s).law (fun q => q.answer h))
      (bucketBadStates h initial T R) ≤ (confidence : ℝ)⁻¹ := by
  classical
  have hgood : BucketInvariant h initial T s ∧ s ∉ bucketErrorEvent h R := by
    simpa [bucketBadStates] using hs
  apply (eventProbability_mono_support _ (B := bucketErrorEvent h R) ?_).trans
    (bucketStep_error entry initial T R confidence Du Dv h hinit hR hc s hgood.1 hgood.2)
  intro out ho hbad
  have hinv := (bucketStep_invariant entry initial T R confidence Du Dv h s hgood.1 out ho).2
  simpa [bucketBadStates, hinv] using hbad

theorem bucketIterate_law {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (T R confidence Du Dv fuel : ℕ) (s : BucketState N) (oracle : Query G → Bool) :
    (bucketIterate entry T R confidence Du Dv fuel s).law oracle =
      kernelWalk (fun state => (bucketStep entry T R confidence Du Dv state).law oracle) fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [bucketIterate, QueryProgram.law_bind, kernelWalk_succ_first]
    simp_rw [ih]

theorem processBucketProgram_error {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (T R confidence Du Dv : ℕ) (h : HiddenOrder G)
    (hinit : P ⊆ entry.arcs) (hQ : Compatible Q h.rank) (hR : 0 < R) (hc : 0 < confidence) :
    eventProbability ((processBucketProgram entry P Q T R confidence Du Dv).law (fun q => q.answer h))
      (bucketErrorEvent h R) ≤ ((2 * P.card / T + 1 : ℕ) : ℝ) / confidence := by
  classical
  have hstart : bucketInitial P Q ∉ bucketBadStates h P T R := by
    simp only [bucketBadStates, mem_filter, mem_univ, true_and, not_or, not_not]
    exact ⟨bucketInitial_invariant h P Q T hQ, by simp [bucketErrorEvent, bucketInitial]⟩
  have hb := kernelWalk_evolving_event_bound
    (fun state => (bucketStep entry T R confidence Du Dv state).law (fun q => q.answer h))
    (fun _ => bucketBadStates h P T R) ((confidence : ℝ)⁻¹) (by positivity)
    (fun _ state hs => bucketStep_bad entry P T R confidence Du Dv h hinit hR hc state hs)
    (bucketInitial P Q) hstart (2 * P.card / T + 1)
  rw [processBucketProgram, QueryProgram.law_map]
  apply (eventProbability_map_bad_le _ bucketFinalize (bucketErrorEvent h R) (bucketBadStates h P T R) ?_).trans
  · rw [bucketIterate_law]
    simpa [div_eq_mul_inv] using hb
  · intro s _ hs
    have hacc : s ∉ bucketErrorEvent h R := by
      have : BucketInvariant h P T s ∧ s ∉ bucketErrorEvent h R := by simpa [bucketBadStates] using hs
      exact this.2
    cases ht : s.status <;> simp_all [bucketFinalize, bucketErrorEvent]

end GeneralizedSorting
