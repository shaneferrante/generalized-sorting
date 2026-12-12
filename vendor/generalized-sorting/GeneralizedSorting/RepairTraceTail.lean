import GeneralizedSorting.RepairTraceCredit

namespace GeneralizedSorting
open Finset
open scoped BigOperators

theorem repairTrace_vertex_tail {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel C : ℕ) (u : Fin N)
    (hcover : ∀ v w, G.Adj v w → underlyingEdges P.arcs v w) :
    eventProbability (repairTraceLaw P h trials fuel (some (repairInitial P)))
      (univ.filter (fun out => out.1.isSome ∧ repairRecordThreshold N C ≤ (out.2.1 u).val)) ≤
      (((N + 1 : ℕ) : ℝ) ^ (C + 3))⁻¹ := by
  have hh := repairMarkedWalk_confidence P h trials fuel C u hcover
  rw [← repairTrace_mark_law, eventProbability_map_preimage] at hh
  simpa only [mem_filter, mem_univ, true_and] using hh

theorem repairTrace_union_tail {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel C : ℕ)
    (hcover : ∀ v w, G.Adj v w → underlyingEdges P.arcs v w) :
    eventProbability (repairTraceLaw P h trials fuel (some (repairInitial P)))
      (univ.filter (fun out => out.1.isSome ∧ ∃ u, repairRecordThreshold N C ≤ (out.2.1 u).val)) ≤
      (N : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (C + 3))⁻¹ := by
  classical
  let A (u : Fin N) : Finset (RepairTraceValue N fuel) :=
    univ.filter (fun out => out.1.isSome ∧ repairRecordThreshold N C ≤ (out.2.1 u).val)
  have he : univ.filter (fun out : RepairTraceValue N fuel =>
      out.1.isSome ∧ ∃ u, repairRecordThreshold N C ≤ (out.2.1 u).val) = univ.biUnion A := by
    ext out
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, A]
    aesop
  rw [he]
  apply (eventProbability_biUnion_le _ univ A).trans
  have hh := sum_le_sum (s := (univ : Finset (Fin N)))
    (fun u _ => repairTrace_vertex_tail P h trials fuel C u hcover)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hh

theorem repair_union_scale (N C : ℕ) :
    (N : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (C + 3))⁻¹ ≤ (((N + 1 : ℕ) : ℝ) ^ C)⁻¹ := by
  have hn : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  rw [pow_add, mul_inv_rev]
  have hh : (N : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    push_cast
    nlinarith [sq_nonneg (N : ℝ)]
  simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hh
    (show (0 : ℝ) ≤ (((N + 1 : ℕ) : ℝ) ^ C)⁻¹ by positivity)

theorem repairTrace_query_tail {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel C : ℕ)
    (hcover : ∀ v w, G.Adj v w → underlyingEdges P.arcs v w)
    (herrors : (arcErrors h P.arcs).card ≤ repairErrorBudget N) :
    eventProbability (repairTraceLaw P h trials fuel (some (repairInitial P)))
      (univ.filter (fun out => out.1.isSome ∧ repairQueryBudget N C < out.2.2.val)) ≤
      (((N + 1 : ℕ) : ℝ) ^ C)⁻¹ := by
  apply le_trans (b := eventProbability (repairTraceLaw P h trials fuel (some (repairInitial P)))
    (univ.filter (fun out => out.1.isSome ∧ ∃ u, repairRecordThreshold N C ≤ (out.2.1 u).val)))
  · apply finiteExpect_mono_support
    intro out ho
    by_cases hb : out.1.isSome ∧ repairQueryBudget N C < out.2.2.val
    · have hs : ∃ t, out.1 = some t := Option.isSome_iff_exists.mp hb.1
      obtain ⟨t, ht⟩ := hs
      have hc := repairTrace_queries P h trials fuel hcover out ho t ht
      have hex : ∃ u, repairRecordThreshold N C ≤ (out.2.1 u).val := by
        by_contra hn
        push_neg at hn
        have hm : repairTraceMarks out ≤ N * repairRecordThreshold N C := by
          have hh := sum_le_sum (s := (univ : Finset (Fin N))) (fun u _ => (hn u).le)
          simpa [repairTraceMarks] using hh
        dsimp [repairQueryBudget, repairRecordThreshold] at *
        nlinarith
      simp [hb, hex]
    · simp only [mem_filter, mem_univ, true_and, hb, if_false]
      split_ifs <;> norm_num
  · exact (repairTrace_union_tail P h trials fuel C hcover).trans (repair_union_scale N C)

end GeneralizedSorting
