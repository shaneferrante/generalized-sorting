import GeneralizedSorting.ReductionValidity

namespace GeneralizedSorting

open Finset

theorem reduceRounds_failure {N : ℕ} {G : Input N} (M accuracy fuel : ℕ)
    (entry : PredictedEdges G) (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G)
    (hQ : Compatible Q h.rank) (hn : 0 < N) (ha : 0 < accuracy)
    (hdense : 16 * (N : ℝ) * Real.sqrt (((degreeIndices N).card : ℝ) * N) ≤ M)
    (hcap : entry.arcs.card ≤ 2 ^ fuel * M) :
    eventProbability ((reduceRounds M accuracy fuel entry Q).law (fun q => q.answer h))
      (reductionFailure entry h M fuel) ≤
      fuel * ((1 + ((degreeIndices N).card : ℝ) ^ 2) / accuracy) := by
  classical
  induction fuel generalizing entry Q with
  | zero =>
    have hm : entry.arcs.card ≤ M := by simpa using hcap
    have hg := reduceStop_good entry Q h hQ M 0 hm
    simp [reduceRounds, hm, QueryProgram.law, eventProbability, finiteExpect_pure, reductionFailure, hg]
  | succ fuel ih =>
    by_cases hstop : entry.arcs.card ≤ M
    · have hg := reduceStop_good entry Q h hQ M (fuel + 1) hstop
      simp only [reduceRounds, if_pos hstop, QueryProgram.law, eventProbability, finiteExpect_pure]
      simp only [reductionFailure, mem_filter, mem_univ, true_and, hg, not_true_eq_false, if_false]
      positivity
    · have hm : 0 < entry.arcs.card := by omega
      have hden : 16 * (N : ℝ) * Real.sqrt (((degreeIndices N).card : ℝ) * N) ≤ entry.arcs.card :=
        hdense.trans (by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hstop)))
      let p := (reduceProgram entry accuracy Q).law (fun q => q.answer h)
      let f : ReduceOutput G → QueryProgram G (ReduceOutput G) := fun out =>
        if out.finished = true ∧ 2 * out.leftover.arcs.card ≤ entry.arcs.card then
          (reduceRounds M accuracy fuel out.leftover out.known).map (reduceJoin out)
        else .ret { out with finished := false }
      let B : ℝ := (1 + ((degreeIndices N).card : ℝ) ^ 2) / accuracy
      have hp : ∀ out, eventProbability ((f out).law (fun q => q.answer h))
          (reductionFailure entry h M (fuel + 1)) ≤
          (if out ∈ reduceFailure entry h then 1 else 0) + fuel * B := by
        intro out
        by_cases hb : out ∈ reduceFailure entry h
        · simp only [hb, if_true]
          exact (eventProbability_le_one _ _).trans (le_add_of_nonneg_right (by dsimp [B]; positivity))
        · have hg : ReduceGood entry h out := by simpa [reduceFailure] using hb
          have hc : out.finished = true ∧ 2 * out.leftover.arcs.card ≤ entry.arcs.card := ⟨hg.2.1, hg.2.2.2⟩
          have hnext : out.leftover.arcs.card ≤ 2 ^ fuel * M := by
            rw [pow_succ] at hcap
            nlinarith [hc.2]
          have ht := ih out.leftover out.known hg.1.1 hnext
          have hmap := eventProbability_map_bad_le
            ((reduceRounds M accuracy fuel out.leftover out.known).law (fun q => q.answer h))
            (reduceJoin out) (reductionFailure entry h M (fuel + 1))
            (reductionFailure out.leftover h M fuel) (by
              intro last hl hgood
              have hg' : ReductionGood out.leftover h M fuel last := by simpa [reductionFailure] using hgood
              have hknown := (reduceRounds_support M accuracy fuel out.leftover out.known h hg.1.1 last hl).1
              simpa [reductionFailure] using reduceJoin_good entry h M fuel out last hg hg' hknown)
          simpa [f, hc, hb, QueryProgram.law_map, B] using hmap.trans ht
      have hbound := finiteExpect_mono p hp
      rw [finiteExpect_add, finiteExpect_const] at hbound
      have hfirst := reduceProgram_failure entry accuracy Q h hQ hn hm ha hden
      simp only [reduceRounds, if_neg hstop, QueryProgram.law_bind, eventProbability, finiteExpect_bind]
      change finiteExpect p (fun out => eventProbability ((f out).law _) _) ≤ _
      apply hbound.trans
      have hadd := add_le_add_right hfirst ((fuel : ℝ) * B)
      dsimp [B] at hadd ⊢
      push_cast
      convert hadd using 1; ring

end GeneralizedSorting
