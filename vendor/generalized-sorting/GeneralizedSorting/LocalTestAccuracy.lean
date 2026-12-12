import GeneralizedSorting.LocalInvariant

/-! One-step accuracy of both kinds of learner test, conditional on the
actual frozen prediction being balanced. Truthful test outputs preserve the
global potential; only a false clean result can violate the invariant.
-/

namespace GeneralizedSorting

open Finset

noncomputable def localBadStates {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r step : ℕ) : Finset (LocalState N m H) := by
  classical
  exact Finset.univ.filter (fun s => ¬LocalGood edgeAt rows h r step s)

theorem eventProbability_map_bad_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (p : PMF α) (f : α → β) (B : Finset β) (C : Finset α)
    (h : ∀ a ∈ p.support, a ∉ C → f a ∉ B) :
    eventProbability (p.map f) B ≤ eventProbability p C := by
  rw [eventProbability, finiteExpect_map]
  apply finiteExpect_mono_support
  intro a ha
  by_cases hc : a ∈ C
  · simp only [hc, if_true]
    split_ifs <;> norm_num
  · simp [hc, h a ha hc]

theorem localGood_test_charge {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r step : ℕ) (s : LocalState N m H)
    (hg : LocalGood edgeAt rows h r step s) (hs : s.status = .running)
    (p : PairPrediction N) [Nonempty (Extension s.known)] (hp : BalancedPrediction s.known p)
    (S : Finset (Fin m)) (R confidence : ℕ) (output : TestOutput N m)
    (ho : output ∈ ((subsetTestProgram edgeAt (edgeLabels edgeAt p) s.known S R confidence).law
      (fun q => q.answer h)).support) (hi : output.2 ≠ none) :
    LocalGood edgeAt rows h r (step + 1) (localCharge s output.1) := by
  have ht := subsetTest_support_sound edgeAt (edgeLabels edgeAt p) h s.known hg.known S R confidence output ho
  have hc := subsetTest_support_contraction edgeAt p h s.known hp S R confidence output ho hi
  exact localGood_charge edgeAt rows h r step s hg hs output.1 ht.2 hc

theorem localReference_failure {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r confidence step : ℕ)
    (hr : 0 < r) (hc : 0 < confidence) (s : LocalState N m H)
    (hg : LocalGood edgeAt rows h r step s) (hs : s.status = .running) (hrow : s.row.val < N)
    (p : PairPrediction N) [Nonempty (Extension s.known)] (hp : BalancedPrediction s.known p) :
    eventProbability (((subsetTestProgram edgeAt (edgeLabels edgeAt p) s.known
      (rows ⟨s.row.val, hrow⟩) (6 * r) confidence).map
      (localReferenceResponse s hrow (edgeLabels edgeAt p))).law (fun q => q.answer h))
      (localBadStates edgeAt rows h r (step + 1)) ≤ (confidence : ℝ)⁻¹ := by
  classical
  let labels := edgeLabels edgeAt p
  let S := rows ⟨s.row.val, hrow⟩
  let test := (subsetTestProgram edgeAt labels s.known S (6 * r) confidence).law (fun q => q.answer h)
  rw [QueryProgram.law_map]
  by_cases hacc : 3 * r * (disagreements S labels (fun i => (edgeAt i).answer h)).card ≤ S.card
  · have hall : ∀ output ∈ test.support,
        LocalGood edgeAt rows h r (step + 1) (localReferenceResponse s hrow labels output) := by
      intro output ho
      cases he : output.2 with
      | none =>
        have ht := subsetTest_support_sound edgeAt labels h s.known hg.known S (6 * r) confidence output ho
        have hx : output = (output.1, none) := Prod.ext rfl he
        rw [hx]
        exact localGood_reference edgeAt rows h r step s hg hs hrow labels output.1 ht.2 ht.1 hacc
      | some i =>
        simpa [localReferenceResponse, he] using
          localGood_test_charge edgeAt rows h r step s hg hs p hp S (6 * r) confidence output ho
            (by simp [he])
    have hz := eventProbability_map_bad_le test (localReferenceResponse s hrow labels)
      (localBadStates edgeAt rows h r (step + 1)) ∅ (by
        intro output ho _
        simpa [localBadStates] using hall output ho)
    have hz' : eventProbability (test.map (localReferenceResponse s hrow labels))
        (localBadStates edgeAt rows h r (step + 1)) ≤ 0 := by
      simpa [eventProbability, finiteExpect_const] using hz
    exact hz'.trans (by positivity)
  · have hS : 0 < S.card := by
      by_contra hz
      have he : S = ∅ := card_eq_zero.mp (by omega)
      simp [he, disagreements] at hacc
    have hd : 2 * S.card ≤ (6 * r) * (disagreements S labels (fun i => (edgeAt i).answer h)).card := by
      nlinarith
    have hle := eventProbability_map_bad_le test (localReferenceResponse s hrow labels)
      (localBadStates edgeAt rows h r (step + 1)) (cleanTestEvent N m) (by
        intro output ho hclean
        have hi : output.2 ≠ none := by simpa [cleanTestEvent] using hclean
        have hg' := localGood_test_charge edgeAt rows h r step s hg hs p hp S (6 * r) confidence output ho hi
        cases he : output.2 with
        | none => exact (hi he).elim
        | some i => simpa [localBadStates, localReferenceResponse, he] using hg')
    exact hle.trans (subsetTestProgram_miss edgeAt labels _ s.known S (6 * r) confidence
      (by omega) hc hS hd)

theorem localReconcile_failure {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r confidence step : ℕ)
    (hr : 0 < r) (hc : 0 < confidence) (s : LocalState N m H)
    (hg : LocalGood edgeAt rows h r step s) (hs : s.status = .running) (hrow : ¬s.row.val < N)
    (p : PairPrediction N) [Nonempty (Extension s.known)] (hp : BalancedPrediction s.known p)
    (v : Fin N) (hv : findBadRow rows s.reference (edgeLabels edgeAt p) r = some v) :
    eventProbability (((subsetTestProgram edgeAt (edgeLabels edgeAt p) s.known
      (disagreements (rows v) (edgeLabels edgeAt p) (s.reference v)) 4 confidence).map
      (localReconcileResponse s)).law (fun q => q.answer h))
      (localBadStates edgeAt rows h r (step + 1)) ≤ (confidence : ℝ)⁻¹ := by
  classical
  let labels := edgeLabels edgeAt p
  let S := disagreements (rows v) labels (s.reference v)
  let test := (subsetTestProgram edgeAt labels s.known S 4 confidence).law (fun q => q.answer h)
  have hS : 0 < S.card := card_pos.mpr (findBadRow_nonempty rows s.reference labels r hv)
  have href := hg.reference v (by have := v.isLt; omega)
  have hhalf := reconciliation_error_half (rows v) labels (s.reference v) (fun i => (edgeAt i).answer h)
    r hr href (findBadRow_some rows s.reference labels r hv)
  change S.card ≤ 2 * (disagreements S labels (fun i => (edgeAt i).answer h)).card at hhalf
  have hd : 2 * S.card ≤ 4 * (disagreements S labels (fun i => (edgeAt i).answer h)).card := by omega
  rw [QueryProgram.law_map]
  have hle := eventProbability_map_bad_le test (localReconcileResponse s)
    (localBadStates edgeAt rows h r (step + 1)) (cleanTestEvent N m) (by
      intro output ho hclean
      have hi : output.2 ≠ none := by simpa [cleanTestEvent] using hclean
      have hg' := localGood_test_charge edgeAt rows h r step s hg hs p hp S 4 confidence output ho hi
      cases he : output.2 with
      | none => exact (hi he).elim
      | some i => simpa [localBadStates, localReconcileResponse, he] using hg')
  exact hle.trans (subsetTestProgram_miss edgeAt labels _ s.known S 4 confidence (by decide) hc hS hd)

end GeneralizedSorting
