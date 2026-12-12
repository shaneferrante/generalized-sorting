import GeneralizedSorting.RepairTraceTail

namespace GeneralizedSorting
open Finset

theorem repairTrace_finish_law {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel : ℕ) (s : RepairState N) :
    (repairTraceLaw P h trials fuel (some s)).map (fun out => repairFinish out.1) =
      (repairLoop P trials fuel s).law (fun q => q.answer h) := by
  rw [← QueryProgram.costLaw_value, ← repairTrace_cost_law, PMF.map_comp]
  rfl

theorem cappedRepair_trace_law {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel budget : ℕ) :
    ((cappedRepair P trials fuel budget).law (fun q => q.answer h)) =
      (repairTraceLaw P h trials fuel (some (repairInitial P))).map
        (fun out => (cappedOutput budget (repairTraceCost out)).join.bind repairOutput) := by
  rw [cappedRepair, QueryProgram.law_map, QueryProgram.limit_law, ← repairTrace_cost_law,
    PMF.map_comp, PMF.map_comp]
  rfl

theorem cappedRepair_failure_le {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel budget : ℕ)
    (hcover : ∀ v w, G.Adj v w → underlyingEdges P.arcs v w) :
    (((cappedRepair P trials fuel budget).law (fun q => q.answer h)) none).toReal ≤
      (((repairLoop P trials fuel (repairInitial P)).law (fun q => q.answer h)) none).toReal +
      eventProbability (repairTraceLaw P h trials fuel (some (repairInitial P)))
        (univ.filter (fun out => out.1.isSome ∧ budget < out.2.2.val)) := by
  classical
  let p := repairTraceLaw P h trials fuel (some (repairInitial P))
  let A : Finset (RepairTraceValue N fuel) := univ.filter (fun out => repairFinish out.1 = none)
  let B : Finset (RepairTraceValue N fuel) := univ.filter (fun out => out.1.isSome ∧ budget < out.2.2.val)
  have he : eventProbability p A =
      (((repairLoop P trials fuel (repairInitial P)).law (fun q => q.answer h)) none).toReal := by
    rw [pmf_point_expectation, ← repairTrace_finish_law, finiteExpect_map]
    simp only [eventProbability, A, mem_filter, mem_univ, true_and, p]
  have hb : (((cappedRepair P trials fuel budget).law (fun q => q.answer h)) none).toReal ≤
      eventProbability p (A ∪ B) := by
    rw [cappedRepair_trace_law, pmf_point_expectation, finiteExpect_map]
    apply finiteExpect_mono_support
    intro out ho
    by_cases ha : repairFinish out.1 = none
    · have hm : out ∈ A ∪ B := mem_union_left B (mem_filter.mpr ⟨mem_univ _, ha⟩)
      simp only [hm, if_true]
      split_ifs <;> norm_num
    · cases hf : repairFinish out.1 with
      | none => exact (ha hf).elim
      | some t =>
        have ht : some t ∈ ((repairLoop P trials fuel (repairInitial P)).law (fun q => q.answer h)).support := by
          rw [← repairTrace_finish_law]
          exact (PMF.mem_support_map_iff _ _ _).mpr ⟨out, ho, hf⟩
        obtain ⟨hi, htfull⟩ := repairLoop_support P h trials fuel (repairInitial P) (repairInitial_invariant P h) t ht
        have hout := repairOutput_correct P h t hi hcover htfull
        by_cases hq : out.2.2.val ≤ budget
        · simp only [cappedOutput, repairTraceCost, hq, if_true, hf, Option.join_some, Option.bind_some, hout]
          simp only [Option.some_ne_none, if_false]
          split_ifs <;> norm_num
        · have hs : out.1.isSome := by
            cases hx : out.1 with
            | none => simp [hx, repairFinish] at hf
            | some s => rfl
          have hm : out ∈ A ∪ B := mem_union_right A (mem_filter.mpr ⟨mem_univ _, hs, Nat.lt_of_not_ge hq⟩)
          simp only [hm, if_true]
          split_ifs <;> norm_num
  exact hb.trans ((eventProbability_union_le p A B).trans_eq (by rw [he]))

theorem cappedRepair_failure {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (C : ℕ)
    (hcover : ∀ v w, G.Adj v w → underlyingEdges P.arcs v w)
    (herrors : (arcErrors h P.arcs).card ≤ repairErrorBudget N) :
    (((cappedRepair P (repairTrials N C) (repairFuel N) (repairQueryBudget N C)).law
      (fun q => q.answer h)) none).toReal ≤ 2 * (((N + 1 : ℕ) : ℝ) ^ C)⁻¹ := by
  have h1 := cappedRepair_failure_le P h (repairTrials N C) (repairFuel N) (repairQueryBudget N C) hcover
  have h2 := repair_uncapped_failure P h C hcover
  have h3 := repairTrace_query_tail P h (repairTrials N C) (repairFuel N) C hcover herrors
  linarith

end GeneralizedSorting
