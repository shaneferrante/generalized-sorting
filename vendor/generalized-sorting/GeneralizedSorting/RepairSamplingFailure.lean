import GeneralizedSorting.RepairStep

namespace GeneralizedSorting

theorem drawAction_none {N : ℕ} {G : Input N} {α β : Type*} [Fintype α]
    (xs : List α) (trials : ℕ) (action : α → QueryProgram G β) (oracle : Query G → Bool) :
    (drawAction xs trials action).law oracle none = (sampleListProgram xs trials).law none := by
  classical
  rw [drawAction, QueryProgram.law_bind, QueryProgram.fromBits_law, PMF.bind_apply, tsum_fintype,
    Fintype.sum_option]
  simp [QueryProgram.law, QueryProgram.law_map, PMF.map_apply]

theorem repairAt_failure {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (trials : ℕ) (s : RepairState N) (hs : RepairInvariant P h s) (u : Fin N) :
    (((repairAt P trials s u).law (fun q => q.answer h)) none).toReal ≤ (1 / 2 : ℝ) ^ trials := by
  classical
  unfold repairAt
  split
  next hempty => simp [QueryProgram.law]
  next hnonempty =>
    split
    next hout =>
      split
      next hpairs =>
        have hex := repairMaximum_exists s.known s.processed (s.remaining u) h.rank hs.truthful
          (Finset.nonempty_iff_ne_empty.mpr hnonempty) (repairPairs_empty_chain s u hout hpairs)
        obtain ⟨v, hv⟩ := hex
        rw [hv, QueryProgram.law_map]
        simp [PMF.map_apply]
      next hpairs =>
        rw [drawAction_none]
        exact sampleListProgram_failure _ trials hpairs
    next hout =>
      rw [drawAction_none]
      exact sampleListProgram_failure _ trials hout

theorem repairStep_failure {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (trials : ℕ) (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (ha : s.processed ≠ Finset.univ) :
    (((repairStep P trials s).law (fun q => q.answer h)) none).toReal ≤ (1 / 2 : ℝ) ^ trials := by
  obtain ⟨u, hu⟩ := repairSelect_exists P h s hs hcover ha
  rw [repairStep, hu]
  exact repairAt_failure P h trials s hs u

end GeneralizedSorting
