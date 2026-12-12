import GeneralizedSorting.RepairExpiration

/-! The correct certificate candidates are fixed suffix pools of expiration
stages. Pair pools have this interpretation after all true predecessors have
been processed; actual outside-empty tests supply that premise. -/

namespace GeneralizedSorting
open Finset

noncomputable def repairSinglePool {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (u : Fin N) (k : ℕ) : Finset (Fin N) :=
  (correctIncoming P h u).filter (fun v => k < repairExpiry P h (.single v))

noncomputable def repairPairPool {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (u : Fin N) (k : ℕ) : Finset (Fin N × Fin N) :=
  univ.filter (fun e => e.1 < e.2 ∧ e.1 ∈ correctIncoming P h u ∧
    e.2 ∈ correctIncoming P h u ∧ k < repairExpiry P h (.pair e.1 e.2))

theorem repairSinglePool_card {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (u : Fin N) (k : ℕ) : (repairSinglePool P h u k).card ≤ N := by
  simpa using card_le_univ (repairSinglePool P h u k)

theorem repairPairPool_card {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (u : Fin N) (k : ℕ) : (repairPairPool P h u k).card ≤ N ^ 2 := by
  simpa [sq] using card_le_univ (repairPairPool P h u k)

theorem repairSinglePool_antitone {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (u : Fin N) : Antitone (repairSinglePool P h u) := by
  intro a b hab v hv
  have he := mem_filter.mp hv
  exact mem_filter.mpr ⟨he.1, hab.trans_lt he.2⟩

theorem repairPairPool_antitone {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (u : Fin N) : Antitone (repairPairPool P h u) := by
  intro a b hab e he
  have hm := (mem_filter.mp he).2
  exact mem_filter.mpr ⟨mem_univ _, hm.1, hm.2.1, hm.2.2.1, hab.trans_lt hm.2.2.2⟩

theorem repairOutside_nodup {N : ℕ} (s : RepairState N) (u : Fin N) : (repairOutside s u).Nodup :=
  (List.nodup_finRange N).filter _

theorem repairPairs_nodup {N : ℕ} (s : RepairState N) (u : Fin N) : (repairPairs s u).Nodup :=
  (allPairs_nodup N).filter _

theorem repairOutside_correct_pool {N : ℕ} {G : Input N} {P : PredictedEdges G}
    {h : HiddenOrder G} {trials : ℕ} {s : RepairState N} (hr : RepairReachable P h trials s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (u : Fin N) :
    (repairOutside s u).toFinset.filter (fun v => v ∈ correctIncoming P h u) =
      repairSinglePool P h u s.processed.card := by
  ext v
  by_cases hv : v ∈ correctIncoming P h u
  · have hh := hr.invariant.correct_sub u hv
    have he := repair_reachable_certificate_expiry hr hcover (.single v)
      (by intro x y hx; cases hx)
    simpa [repairSinglePool, mem_repairOutside, hh, hv, RepairCertificate.valid] using he
  · simp [repairSinglePool, hv]

theorem repairPairs_correct_pool {N : ℕ} {G : Input N} {P : PredictedEdges G}
    {h : HiddenOrder G} {trials : ℕ} {s : RepairState N} (hr : RepairReachable P h trials s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (u : Fin N)
    (hout : repairOutside s u = []) :
    (repairPairs s u).toFinset.filter (fun e =>
      e.1 ∈ correctIncoming P h u ∧ e.2 ∈ correctIncoming P h u) =
      repairPairPool P h u s.processed.card := by
  ext e
  by_cases hc : e.1 ∈ correctIncoming P h u ∧ e.2 ∈ correctIncoming P h u
  · have hv := hr.invariant.correct_sub u hc.1
    have hw := hr.invariant.correct_sub u hc.2
    have hp := repairOutside_empty s u hout
    have he := repair_reachable_certificate_expiry hr hcover (.pair e.1 e.2)
      (by intro x y hx; cases hx; exact ⟨hp hv, hp hw⟩)
    simp [repairPairPool, mem_repairPairs, hc.1, hc.2, hv, hw, he]
  · simp only [mem_filter, List.mem_toFinset, mem_repairPairs, repairPairPool, mem_univ, true_and]
    tauto

end GeneralizedSorting
