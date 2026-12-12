import GeneralizedSorting.RepairTraceCost

namespace GeneralizedSorting
open Finset
open scoped BigOperators

def repairTraceMarks {N fuel : ℕ} (out : RepairTraceValue N fuel) : ℕ := ∑ u, (out.2.1 u).val

theorem repairTraceCons_marks {N fuel : ℕ} (s t : RepairState N) (q : Fin 3)
    (last : RepairTraceValue N fuel) :
    repairTraceMarks (repairTraceCons (some s) (some t, q) last) = repairMarks s t + repairTraceMarks last := by
  have he : ∀ u, (markCount (repairMark s t u) (last.2.1 u)).val =
      (if repairMark s t u then 1 else 0) + (last.2.1 u).val := by
    intro u
    cases repairMark s t u <;> simp [markCount, Nat.add_comm]
  simp only [repairTraceMarks, repairTraceCons, repairOptionMark, he, sum_add_distrib]
  congr 1
  simp only [repairMarks, card_eq_sum_ones, sum_filter]

theorem repairTrace_credit {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel : ℕ)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v)
    (s : RepairState N) (hs : RepairInvariant P h s) (out : RepairTraceValue N fuel)
    (ho : out ∈ (repairTraceLaw P h trials fuel (some s)).support) (t : RepairState N)
    (ht : out.1 = some t) :
    RepairInvariant P h t ∧ out.2.2.val + 2 * remainingTotal t + 2 * s.processed.card ≤
      2 * remainingTotal s + 2 * t.processed.card + 2 * repairTraceMarks out := by
  induction fuel generalizing s with
  | zero =>
    simp only [repairTraceLaw, PMF.support_pure, Set.mem_singleton_iff] at ho
    subst out
    have he : s = t := Option.some.inj ht
    subst t
    exact ⟨hs, by simp [repairTraceMarks]⟩
  | succ fuel ih =>
    by_cases ha : s.processed = univ
    · rw [repairTrace_finished P h trials (fuel + 1) s ha, PMF.support_pure, Set.mem_singleton_iff] at ho
      subst out
      have he : s = t := Option.some.inj ht
      subst t
      exact ⟨hs, by simp [repairTraceMarks]⟩
    · rw [repairTraceLaw] at ho
      obtain ⟨first, hf, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
      obtain ⟨last, hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
      rcases first with ⟨mid, q⟩
      cases mid with
      | none =>
        rw [repairTrace_none, PMF.support_pure, Set.mem_singleton_iff] at hl
        simp [hl, repairTraceCons] at ht
      | some mid =>
        have hf' : (some mid, q) ∈ ((repairStep P trials s).boundedCostLaw (fun q => q.answer h) 2).support := by
          simpa only [repairCostKernel, if_neg ha] using hf
        have hcost := (repairStep P trials s).boundedCostLaw_support (fun q => q.answer h) 2
          (repairStep_queries P trials s) (some mid, q) hf'
        have hstep : some mid ∈ ((repairStep P trials s).law (fun q => q.answer h)).support := by
          rw [← QueryProgram.costLaw_value]
          exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(some mid, q.val), hcost, rfl⟩
        have hmid := repairStep_support P h trials s hs mid hstep
        have hlast : last.1 = some t := ht
        obtain ⟨hi, hb⟩ := ih mid hmid last hl hlast
        have hc := repairStep_cost_credit P h trials s hs hcover mid q.val hcost
        refine ⟨hi, ?_⟩
        rw [repairTraceCons_marks]
        change q.val + last.2.2.val + 2 * remainingTotal t + 2 * s.processed.card ≤ _
        omega

theorem repairTrace_queries {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel : ℕ)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v)
    (out : RepairTraceValue N fuel) (ho : out ∈ (repairTraceLaw P h trials fuel (some (repairInitial P))).support)
    (t : RepairState N) (ht : out.1 = some t) :
    out.2.2.val ≤ 2 * ((arcErrors h P.arcs).card + N) + 2 * repairTraceMarks out := by
  obtain ⟨hi, hc⟩ := repairTrace_credit P h trials fuel hcover (repairInitial P) (repairInitial_invariant P h) out ho t ht
  have he := repair_removed_le_errors P h t hi
  have hn : t.processed.card ≤ N := by simpa using t.processed.card_le_univ
  have hz : (repairInitial P).processed.card = 0 := rfl
  omega

end GeneralizedSorting
