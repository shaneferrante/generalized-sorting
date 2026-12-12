import GeneralizedSorting.RepairAccepted

/-! Analysis-only canonical insertion schedule. Hidden order enters these
specifications, never the executable repair algorithm. -/

namespace GeneralizedSorting
open Finset

noncomputable def repairTruth {N : ℕ} {G : Input N} (h : HiddenOrder G) :
    Finset (Fin N × Fin N) := by
  classical
  exact univ.filter (fun e => G.Adj e.1 e.2 ∧ h.Before e.1 e.2)

@[simp] theorem mem_repairTruth {N : ℕ} {G : Input N} (h : HiddenOrder G) (u v : Fin N) :
    (u, v) ∈ repairTruth h ↔ G.Adj u v ∧ h.Before u v := by
  classical
  simp [repairTruth]

theorem repairTruth_complete {N : ℕ} {G : Input N} (h : HiddenOrder G) (A : Finset (Fin N)) :
    InducedComplete h A (repairTruth h) :=
  fun u _ v _ hg hb => (mem_repairTruth h u v).mpr ⟨hg, hb⟩

theorem repair_active_truth {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (u : Fin N) :
    RepairActive P h s.known s.processed u ↔ RepairActive P h (repairTruth h) s.processed u := by
  have he : ∀ v w, processedReach s.known s.processed v w ↔
      processedReach (repairTruth h) s.processed v w := by
    intro v w
    simp only [processedReach, reachableSet_congr_induced s.known (repairTruth h) s.processed
      (fun x hx y hy => (repairInvariant_induced_exact P h s hs hcover hx hy).trans
        (mem_repairTruth h x y).symm)]
  simp only [RepairActive]
  simp_rw [he]

noncomputable def canonicalActive {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (A : Finset (Fin N)) : Finset (Fin N) := by
  classical
  exact univ.filter (fun u => u ∉ A ∧ RepairActive P h (repairTruth h) A u)

@[simp] theorem mem_canonicalActive {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (A : Finset (Fin N)) (u : Fin N) :
    u ∈ canonicalActive P h A ↔ u ∉ A ∧ RepairActive P h (repairTruth h) A u := by
  classical
  simp [canonicalActive]

noncomputable def canonicalNext {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (A : Finset (Fin N)) : Option (Fin N) := by
  classical
  exact if he : (canonicalActive P h A).Nonempty then some ((canonicalActive P h A).min' he) else none

theorem canonicalNext_spec {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (A : Finset (Fin N)) {u : Fin N} (hu : canonicalNext P h A = some u) :
    u ∉ A ∧ RepairActive P h (repairTruth h) A u := by
  classical
  unfold canonicalNext at hu
  split at hu
  next he =>
    have hu' := Option.some.inj hu
    rw [← hu']
    exact (mem_canonicalActive P h A _).mp (min'_mem _ he)
  next he => simp at hu

theorem canonicalNext_minimal {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (A : Finset (Fin N)) {u v : Fin N}
    (hu : canonicalNext P h A = some u) (hv : v ∉ A)
    (ha : RepairActive P h (repairTruth h) A v) : u ≤ v := by
  classical
  unfold canonicalNext at hu
  split at hu
  next he =>
    have hu' := Option.some.inj hu
    rw [← hu']
    exact min'_le _ _ ((mem_canonicalActive P h A v).mpr ⟨hv, ha⟩)
  next he => simp at hu

theorem canonicalNext_exists {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (A : Finset (Fin N)) (ha : A ≠ univ) :
    ∃ u, canonicalNext P h A = some u := by
  classical
  obtain ⟨u, hu, hactive⟩ := repair_active_exists P h (repairTruth h) A (repairTruth_complete h A) ha
  have he : (canonicalActive P h A).Nonempty :=
    ⟨u, (mem_canonicalActive P h A u).mpr ⟨hu, hactive⟩⟩
  exact ⟨_, dif_pos he⟩

/-- Whenever repair accepts its selected active vertex, it is the canonical
minimum active vertex for that processed set. -/
theorem repairSelect_eq_canonical {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) {u : Fin N}
    (hu : repairSelect s = some u) (ha : RepairActive P h s.known s.processed u) :
    canonicalNext P h s.processed = some u := by
  have hout := (repairSelect_spec s hu).1
  have hn : s.processed ≠ univ := by intro he; exact hout (he ▸ mem_univ u)
  obtain ⟨v, hv⟩ := canonicalNext_exists P h s.processed hn
  have hvs := canonicalNext_spec P h s.processed hv
  have huv := repairSelect_le_active P h s hs hu hvs.1
    ((repair_active_truth P h s hs hcover v).mpr hvs.2)
  have hvu := canonicalNext_minimal P h s.processed hv hout
    ((repair_active_truth P h s hs hcover u).mp ha)
  simpa [le_antisymm huv hvu] using hv

noncomputable def repairSchedule {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) : ℕ → Finset (Fin N)
  | 0 => ∅
  | k + 1 => match canonicalNext P h (repairSchedule P h k) with
    | none => repairSchedule P h k
    | some u => insert u (repairSchedule P h k)

theorem repairSchedule_subset_succ {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (k : ℕ) : repairSchedule P h k ⊆ repairSchedule P h (k + 1) := by
  simp only [repairSchedule]
  split
  · exact Subset.rfl
  · exact subset_insert _ _

theorem repairSchedule_card {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (k : ℕ) : (repairSchedule P h k).card = min k N := by
  induction k with
  | zero => simp [repairSchedule]
  | succ k ih =>
    by_cases ha : repairSchedule P h k = univ
    · have hc : N ≤ k := by
        have hi : N = min k N := by simpa [ha] using ih
        omega
      have hn : canonicalNext P h (repairSchedule P h k) = none := by
        cases he : canonicalNext P h (repairSchedule P h k) with
        | none => rfl
        | some u => exact False.elim ((canonicalNext_spec P h _ he).1 (ha ▸ mem_univ u))
      rw [repairSchedule, hn]
      simp [ha, Nat.min_eq_right (by omega : N ≤ k + 1)]
    · obtain ⟨u, hu⟩ := canonicalNext_exists P h _ ha
      have hc : (repairSchedule P h k).card < N := by
        have hle : (repairSchedule P h k).card ≤ N := by
          simpa using card_le_univ (repairSchedule P h k)
        have hne : (repairSchedule P h k).card ≠ N := by
          intro he
          exact ha (eq_univ_of_card _ (by simpa using he))
        exact lt_of_le_of_ne hle hne
      have hk : k < N := by omega
      simp [repairSchedule, hu, card_insert_of_notMem (canonicalNext_spec P h _ hu).1,
        ih, Nat.min_eq_left (by omega : k + 1 ≤ N), Nat.min_eq_left (le_of_lt hk)]

theorem repairSchedule_full {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) : repairSchedule P h N = univ := by
  apply eq_univ_of_card
  simp [repairSchedule_card]

theorem repairStep_schedule {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v)
    (ha : s.processed = repairSchedule P h s.processed.card) (out : RepairState N)
    (ho : some out ∈ ((repairStep P trials s).law (fun q => q.answer h)).support) :
    out.processed = repairSchedule P h out.processed.card := by
  rcases repairStep_processed P h trials s hs out ho with he | ⟨u, hu, hout, he, hactive⟩
  · simpa [he] using ha
  · have hc := repairSelect_eq_canonical P h s hs hcover hu hactive
    have hcard : out.processed.card = s.processed.card + 1 := by
      rw [he, card_insert_of_notMem hout]
    rw [hcard, repairSchedule, ← ha, hc]
    exact he

end GeneralizedSorting
