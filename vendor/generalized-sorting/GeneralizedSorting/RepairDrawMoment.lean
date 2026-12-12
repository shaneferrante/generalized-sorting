import GeneralizedSorting.RepairMark

namespace GeneralizedSorting
open Finset

theorem repairSingle_draw_moment {N : ℕ} {G : Input N} {P : PredictedEdges G}
    {h : HiddenOrder G} {trials : ℕ} {s : RepairState N} (hr : RepairReachable P h trials s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) {u : Fin N}
    (hu : repairSelect s = some u) (hout : repairOutside s u ≠ []) :
    finiteExpect ((drawAction (repairOutside s u) trials (repairSingleAction P s u)).law
      (fun q => q.answer h)) (fun out => out.elim 0 (fun t => repairWeight P h s t u)) ≤
      repairRecordPotential P h s u := by
  have he := repairOutside_correct_pool hr hcover u
  have ha : repairSinglePool P h u s.processed.card ⊆ (repairOutside s u).toFinset := by
    rw [← he]
    exact filter_subset _ _
  have hm : ∀ v ∈ repairOutside s u, v ∈ repairSinglePool P h u s.processed.card ↔
      v ∈ correctIncoming P h u := by
    intro v hv
    rw [← he]
    simp [hv]
  have hb := drawAction_record_moment (repairOutside s u) trials hout (repairOutside_nodup s u)
    (repairSinglePool P h u s.processed.card) ha (fun v => repairExpiry P h (.single v))
    ((repairPairPool P h u s.processed.card).card + 1 : ℝ) (by positivity)
    (repairSingleAction P s u) (fun q => q.answer h) (fun t => repairWeight P h s t u) (by
      intro v hv
      have hp := (mem_filter.mp (hr.invariant.remaining_sub u (mem_repairOutside s u v |>.mp hv).1)).2
      apply (repairSingleAction_weight hr hcover hu v hp).trans_eq
      unfold singleRecordScore
      simp only [hm v hv]
      ring)
  apply hb.trans_eq
  rw [repairRecordPotential_selected hr hcover hu]
  push_cast
  ring

theorem repairPair_draw_moment {N : ℕ} {G : Input N} {P : PredictedEdges G}
    {h : HiddenOrder G} {trials : ℕ} {s : RepairState N} (hr : RepairReachable P h trials s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) {u : Fin N}
    (hu : repairSelect s = some u) (hout : repairOutside s u = []) (hpairs : repairPairs s u ≠ []) :
    finiteExpect ((drawAction (repairPairs s u) trials (fun e => repairPairAction P s u e.1 e.2)).law
      (fun q => q.answer h)) (fun out => out.elim 0 (fun t => repairWeight P h s t u)) ≤
      repairRecordPotential P h s u := by
  have he := repairPairs_correct_pool hr hcover u hout
  have ha : repairPairPool P h u s.processed.card ⊆ (repairPairs s u).toFinset := by
    rw [← he]
    exact filter_subset _ _
  have hm : ∀ e ∈ repairPairs s u, e ∈ repairPairPool P h u s.processed.card ↔
      e.1 ∈ correctIncoming P h u ∧ e.2 ∈ correctIncoming P h u := by
    intro e he'
    rw [← he]
    simp [he']
  have hb := drawAction_record_moment (repairPairs s u) trials hpairs (repairPairs_nodup s u)
    (repairPairPool P h u s.processed.card) ha (fun e => repairExpiry P h (.pair e.1 e.2))
    ((repairSinglePool P h u s.processed.card).card + 1 : ℝ) (by positivity)
    (fun e => repairPairAction P s u e.1 e.2) (fun q => q.answer h) (fun t => repairWeight P h s t u) (by
      intro e he'
      have hh := (mem_repairPairs s u e).mp he'
      have hv := (mem_filter.mp (hr.invariant.remaining_sub u hh.2.1)).2
      have hw := (mem_filter.mp (hr.invariant.remaining_sub u hh.2.2.1)).2
      apply (repairPairAction_weight hr hcover hu e.1 e.2 hv hw).trans_eq
      unfold pairRecordScore
      simp only [hm e he'])
  apply hb.trans_eq
  rw [repairRecordPotential_selected hr hcover hu]
  push_cast
  rfl

end GeneralizedSorting
