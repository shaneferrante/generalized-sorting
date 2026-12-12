import GeneralizedSorting.RepairDrawMoment
import GeneralizedSorting.RepairForeign

namespace GeneralizedSorting
open Finset

theorem repairAt_selected_moment {N : ℕ} {G : Input N} {P : PredictedEdges G}
    {h : HiddenOrder G} {trials : ℕ} {s : RepairState N} (hr : RepairReachable P h trials s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) {u : Fin N}
    (hu : repairSelect s = some u) :
    finiteExpect ((repairAt P trials s u).law (fun q => q.answer h))
      (fun out => out.elim 0 (fun t => repairWeight P h s t u)) ≤ repairRecordPotential P h s u := by
  unfold repairAt
  split
  next hempty =>
    simp only [QueryProgram.law, finiteExpect_pure, Option.elim_some]
    exact repairWeight_same P h s (repairAccept s u) u
      (card_le_card (subset_insert _ _)) rfl
  next hnonempty =>
    split
    next hout =>
      split
      next hpairs =>
        split
        next hmax => simp only [QueryProgram.law, finiteExpect_pure, Option.elim_none]; positivity
        next v hmax =>
          rw [QueryProgram.law_map, finiteExpect_map]
          exact repairMaximumAction_moment P h s u v u
      next hpairs => exact repairPair_draw_moment hr hcover hu hout hpairs
    next hout => exact repairSingle_draw_moment hr hcover hu hout

/-- Actual one-step exponential-record drift, including zero contribution from
bounded sampling failure. The executable step is unchanged. -/
theorem repairStep_moment {N : ℕ} {G : Input N} {P : PredictedEdges G}
    {h : HiddenOrder G} {trials : ℕ} {s : RepairState N} (hr : RepairReachable P h trials s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (x : Fin N) :
    finiteExpect ((repairStep P trials s).law (fun q => q.answer h))
      (fun out => out.elim 0 (fun t => repairWeight P h s t x)) ≤ repairRecordPotential P h s x := by
  unfold repairStep
  split
  next he => simp only [QueryProgram.law, finiteExpect_pure, Option.elim_none]; positivity
  next u hu =>
    by_cases hx : x = u
    · subst x
      exact repairAt_selected_moment hr hcover hu
    · exact repairAt_foreign_moment P h trials s hr.invariant u x hx

end GeneralizedSorting
