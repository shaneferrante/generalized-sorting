import GeneralizedSorting.RepairRecordPotential

namespace GeneralizedSorting
open Finset

theorem repairProbe_law {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (u v : Fin N) (hp : (v, u) ∈ P.arcs) :
    (repairProbe P s u v).law (fun q => q.answer h) = PMF.pure
      (if v ∈ correctIncoming P h u then (repairAgree s u v, true) else (repairReject s u v, false)) := by
  simp only [repairProbe, dif_pos hp, QueryProgram.law, Query.answer]
  by_cases hb : h.Before v u
  · simp only [HiddenOrder.Before] at hb
    simp [correctIncoming, hp, HiddenOrder.Before, hb]
  · simp only [HiddenOrder.Before] at hb
    simp [correctIncoming, hp, HiddenOrder.Before, hb]

theorem repairSingleAction_law {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (u v : Fin N) (hp : (v, u) ∈ P.arcs) :
    (repairSingleAction P s u v).law (fun q => q.answer h) = PMF.pure
      (if v ∈ correctIncoming P h u then repairStore (repairAgree s u v) u (.single v)
       else repairReject s u v) := by
  rw [repairSingleAction, QueryProgram.law_map, repairProbe_law P h s u v hp, PMF.pure_map]
  by_cases hv : v ∈ correctIncoming P h u <;> simp [hv]

theorem repairPairAction_law {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (u v w : Fin N) (hv : (v, u) ∈ P.arcs) (hw : (w, u) ∈ P.arcs) :
    (repairPairAction P s u v w).law (fun q => q.answer h) = PMF.pure
      (let first := if v ∈ correctIncoming P h u then repairAgree s u v else repairReject s u v
       let second := if w ∈ correctIncoming P h u then repairAgree first u w else repairReject first u w
       if v ∈ correctIncoming P h u ∧ w ∈ correctIncoming P h u then repairStore second u (.pair v w)
       else second) := by
  rw [repairPairAction, QueryProgram.law_bind, repairProbe_law P h s u v hv]
  by_cases hv' : v ∈ correctIncoming P h u <;>
    by_cases hw' : w ∈ correctIncoming P h u <;>
    simp [hv', hw', QueryProgram.law_map, repairProbe_law P h _ u w hw, PMF.pure_map]

theorem repairMaximumAction_law {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (u v : Fin N) (hp : (v, u) ∈ P.arcs) :
    (repairMaximumAction P s u v).law (fun q => q.answer h) = PMF.pure
      (if v ∈ correctIncoming P h u then repairAccept (repairAgree s u v) u
       else repairReject s u v) := by
  rw [repairMaximumAction, QueryProgram.law_map, repairProbe_law P h s u v hp, PMF.pure_map]
  by_cases hv : v ∈ correctIncoming P h u <;> simp [hv]

end GeneralizedSorting
