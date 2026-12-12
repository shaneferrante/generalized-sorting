import GeneralizedSorting.RepairTermination

namespace GeneralizedSorting

open Finset

theorem repair_ideal_active {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s) (u : Fin N)
    (ha : s.remaining u ⊆ s.processed)
    (hc : ∀ v ∈ s.remaining u, ∀ w ∈ s.remaining u, v ≠ w →
      processedReach s.known s.processed v w ∨ processedReach s.known s.processed w v) :
    RepairActive P h s.known s.processed u :=
  ⟨(hs.correct_sub u).trans ha,
    fun v hv w hw hn => hc v (hs.correct_sub u hv) w (hs.correct_sub u hw) hn⟩

theorem repair_active_independent {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s t : RepairState N) (hs : RepairInvariant P h s) (ht : RepairInvariant P h t)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v)
    (ha : s.processed = t.processed) (u : Fin N) :
    RepairActive P h s.known s.processed u ↔ RepairActive P h t.known t.processed u := by
  have he : ∀ v w, processedReach s.known s.processed v w ↔ processedReach t.known t.processed v w := by
    intro v w
    simp only [processedReach, repair_reach_independent P h s t hs ht hcover ha v]
  simp only [RepairActive]
  simp_rw [he]
  rw [ha]

theorem repairSelect_le_active {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s) {u v : Fin N}
    (hu : repairSelect s = some u) (hv : v ∉ s.processed)
    (hactive : RepairActive P h s.known s.processed v) : u ≤ v := by
  apply repairSelect_minimal s hu
  exact mem_filter.mpr ⟨mem_univ _, hv,
    active_has_no_certificate P h s.known s.processed v hactive (s.certificates v) (hs.certificates_sound v)⟩

/-- If the selected vertices in two same-processed-set executions are active,
they are identical despite differences in prior probes and random choices. -/
theorem repair_active_selections_equal {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s t : RepairState N) (hs : RepairInvariant P h s) (ht : RepairInvariant P h t)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v)
    (ha : s.processed = t.processed) {u v : Fin N}
    (hu : repairSelect s = some u) (hv : repairSelect t = some v)
    (hau : RepairActive P h s.known s.processed u) (hav : RepairActive P h t.known t.processed v) : u = v := by
  apply le_antisymm
  · apply repairSelect_le_active P h s hs hu
    · simpa [ha] using (repairSelect_spec t hv).1
    · exact (repair_active_independent P h s t hs ht hcover ha v).mpr hav
  · apply repairSelect_le_active P h t ht hv
    · simpa [← ha] using (repairSelect_spec s hu).1
    · exact (repair_active_independent P h s t hs ht hcover ha u).mp hau

end GeneralizedSorting
