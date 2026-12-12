import GeneralizedSorting.RepairInference
import GeneralizedSorting.PublicEdges

/-! Concrete public repair state and its induced-subgraph invariant.
No hidden order or true incoming set is stored in the state.
-/

namespace GeneralizedSorting

open Finset

structure RepairState (N : ℕ) where
  processed : Finset (Fin N)
  remaining : Fin N → Finset (Fin N)
  known : Finset (Fin N × Fin N)
  certificates : Fin N → RepairCertificate N
  deriving DecidableEq

def predictedIncoming {N : ℕ} {G : Input N} (P : PredictedEdges G) (u : Fin N) : Finset (Fin N) :=
  univ.filter (fun v => (v, u) ∈ P.arcs)

def repairInitial {N : ℕ} {G : Input N} (P : PredictedEdges G) : RepairState N :=
  ⟨∅, predictedIncoming P, ∅, fun _ => .none⟩

structure RepairInvariant {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) : Prop where
  truthful : Compatible s.known h.rank
  legal : ∀ e ∈ s.known, G.Adj e.1 e.2
  remaining_sub : ∀ u, s.remaining u ⊆ predictedIncoming P u
  correct_sub : ∀ u, correctIncoming P h u ⊆ s.remaining u
  removed_known : ∀ u v, (v, u) ∈ P.arcs → v ∉ s.remaining u → (u, v) ∈ s.known
  processed_known : ∀ u ∈ s.processed, ∀ v ∈ s.remaining u, (v, u) ∈ s.known
  certificates_sound : ∀ u, (s.certificates u).sound P h u

theorem repairInitial_invariant {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G) :
    RepairInvariant P h (repairInitial P) := by
  constructor
  · intro e he; simp [repairInitial] at he
  · intro e he; simp [repairInitial] at he
  · intro u; exact Subset.rfl
  · intro u v hv; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩
  · intro u v hv hn
    exact False.elim (hn (mem_filter.mpr ⟨mem_univ _, hv⟩))
  · intro u hu; simp [repairInitial] at hu
  · intro u; trivial

theorem repairInvariant_induced {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) :
    InducedComplete h s.processed s.known := by
  intro u hu v hv hadj hbefore
  rcases hcover u v hadj with hp | hp
  · have hc : u ∈ correctIncoming P h v := mem_filter.mpr ⟨mem_univ _, hp, hbefore⟩
    exact hs.processed_known v hv u (hs.correct_sub v hc)
  · by_cases hr : v ∈ s.remaining u
    · exact False.elim (lt_asymm hbefore (hs.truthful (v, u) (hs.processed_known u hu v hr)))
    · exact hs.removed_known u v hp hr

theorem repairInvariant_induced_exact {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v)
    {u v : Fin N} (hu : u ∈ s.processed) (hv : v ∈ s.processed) :
    (u, v) ∈ s.known ↔ G.Adj u v ∧ h.Before u v :=
  ⟨fun he => ⟨hs.legal (u, v) he, hs.truthful (u, v) he⟩,
    fun he => repairInvariant_induced P h s hs hcover u hu v hv he.1 he.2⟩

/-- A snapshot's reachability is determined by its processed set, not by extra
probes outside that set. This is the noninterference property for repair. -/
theorem repair_reach_independent {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s t : RepairState N) (hs : RepairInvariant P h s) (ht : RepairInvariant P h t)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v)
    (ha : s.processed = t.processed) (u : Fin N) :
    reachableSet s.known s.processed u = reachableSet t.known t.processed u := by
  rw [← ha]
  apply reachableSet_congr_induced
  intro x hx y hy
  exact (repairInvariant_induced_exact P h s hs hcover hx hy).trans
    (repairInvariant_induced_exact P h t ht hcover (ha ▸ hx) (ha ▸ hy)).symm

def repairAccept {N : ℕ} (s : RepairState N) (u : Fin N) : RepairState N :=
  { s with
    processed := insert u s.processed
    known := s.known ∪ (s.remaining u).image (fun v => (v, u)) }

theorem repairAccept_invariant {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s) (u : Fin N)
    (hall : ∀ v ∈ s.remaining u, h.Before v u) : RepairInvariant P h (repairAccept s u) := by
  constructor
  · intro e he
    rcases mem_union.mp he with he | he
    · exact hs.truthful e he
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp he
      exact hall v hv
  · intro e he
    rcases mem_union.mp he with he | he
    · exact hs.legal e he
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp he
      exact P.legal (mem_filter.mp (hs.remaining_sub u hv)).2
  · exact hs.remaining_sub
  · exact hs.correct_sub
  · intro x y hp hn
    exact mem_union_left _ (hs.removed_known x y hp hn)
  · intro x hx y hy
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_union_right _ (mem_image.mpr ⟨y, hy, rfl⟩)
    · exact mem_union_left _ (hs.processed_known x hx y hy)
  · exact hs.certificates_sound

theorem repairAccept_maximum {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s) (u t : Fin N)
    (ht : repairMaximum s.known s.processed (s.remaining u) = some t) (htu : h.Before t u) :
    RepairInvariant P h (repairAccept s u) :=
  repairAccept_invariant P h s hs u
    (repairMaximum_certifies h s.known s.processed (s.remaining u) hs.truthful ht htu)

theorem repairState_finished_correct {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v)
    (ha : s.processed = univ) : initialRank s.known ⟨⟨h.rank, hs.truthful⟩⟩ = h.rank := by
  apply repair_final_rank h s.known hs.truthful
  simpa [ha] using repairInvariant_induced P h s hs hcover

end GeneralizedSorting
