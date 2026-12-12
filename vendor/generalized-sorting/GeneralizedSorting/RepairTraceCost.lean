import GeneralizedSorting.RepairTrace

namespace GeneralizedSorting
open Finset

def repairTraceCost {N fuel : ℕ} (out : RepairTraceValue N fuel) : Option (RepairState N) × ℕ :=
  (repairFinish out.1, out.2.2.val)

/-- Exact joint output/query law of the actual repair loop. The finite trace
records all costs, including costs preceding a later sampler or fuel abort. -/
theorem repairTrace_cost_law {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel : ℕ) (s : RepairState N) :
    (repairTraceLaw P h trials fuel (some s)).map repairTraceCost =
      (repairLoop P trials fuel s).costLaw (fun q => q.answer h) := by
  induction fuel generalizing s with
  | zero =>
    by_cases ha : s.processed = univ <;>
      simp [repairTraceLaw, PMF.pure_map, repairTraceCost, repairFinish, repairLoop, ha, QueryProgram.costLaw]
  | succ fuel ih =>
    by_cases ha : s.processed = univ
    · rw [repairTrace_finished P h trials (fuel + 1) s ha]
      simp [PMF.pure_map, repairTraceCost, repairFinish, repairLoop, ha, QueryProgram.costLaw]
    · rw [repairTraceLaw, PMF.map_bind]
      simp only [repairCostKernel, if_neg ha, repairLoop, QueryProgram.costLaw_bind]
      conv_rhs => rw [← (repairStep P trials s).boundedCostLaw_exact
        (fun q => q.answer h) 2 (repairStep_queries P trials s)]
      rw [PMF.bind_map]
      congr 1
      funext first
      rcases first with ⟨mid, q⟩
      cases mid with
      | none =>
        simp [repairTrace_none, PMF.pure_map, repairTraceCons, repairTraceCost, repairFinish,
          QueryProgram.costLaw]
      | some next =>
        change ((repairTraceLaw P h trials fuel (some next)).map (repairTraceCons (some s) (some next, q))).map
          repairTraceCost = ((repairLoop P trials fuel next).costLaw (fun q => q.answer h)).map
            (fun out => (out.1, q.val + out.2))
        rw [← ih, PMF.map_comp, PMF.map_comp]
        rfl

end GeneralizedSorting
