import GeneralizedSorting.RepairProbe

namespace GeneralizedSorting

open Finset

def repairStore {N : ℕ} (s : RepairState N) (u : Fin N) (c : RepairCertificate N) : RepairState N :=
  { s with certificates := Function.update s.certificates u c }

theorem repairStore_invariant {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s) (u : Fin N) (c : RepairCertificate N)
    (hc : c.sound P h u) : RepairInvariant P h (repairStore s u c) := by
  refine ⟨hs.truthful, hs.legal, hs.remaining_sub, hs.correct_sub, hs.removed_known,
    hs.processed_known, ?_⟩
  intro x
  by_cases hx : x = u
  · subst x; simpa [repairStore] using hc
  · simpa [repairStore, hx] using hs.certificates_sound x

def repairEligible {N : ℕ} (s : RepairState N) : Finset (Fin N) :=
  univ.filter (fun u => u ∉ s.processed ∧ ¬(s.certificates u).valid s.known s.processed)

def repairSelect {N : ℕ} (s : RepairState N) : Option (Fin N) :=
  if he : (repairEligible s).Nonempty then some ((repairEligible s).min' he) else none

theorem repairSelect_spec {N : ℕ} (s : RepairState N) {u : Fin N} (hu : repairSelect s = some u) :
    u ∉ s.processed ∧ ¬(s.certificates u).valid s.known s.processed := by
  unfold repairSelect at hu
  split at hu
  next he =>
    have heu : (repairEligible s).min' he = u := Option.some.inj hu
    have hm : u ∈ repairEligible s := heu ▸ min'_mem _ he
    simpa only [repairEligible, mem_filter, mem_univ, true_and] using hm
  next he => simp at hu

theorem repairSelect_minimal {N : ℕ} (s : RepairState N) {u : Fin N} (hu : repairSelect s = some u)
    {v : Fin N} (hv : v ∈ repairEligible s) : u ≤ v := by
  unfold repairSelect at hu
  split at hu
  next he =>
    have heu : (repairEligible s).min' he = u := Option.some.inj hu
    exact heu ▸ min'_le _ v hv
  next he => simp at hu

theorem repairSelect_exists {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (ha : s.processed ≠ univ) :
    ∃ u, repairSelect s = some u := by
  obtain ⟨u, hu, hc⟩ := exists_uncertified_vertex P h s.known s.processed s.certificates
    hs.certificates_sound (repairInvariant_induced P h s hs hcover) ha
  have he : (repairEligible s).Nonempty := ⟨u, mem_filter.mpr ⟨mem_univ _, hu, hc⟩⟩
  exact ⟨(repairEligible s).min' he, by simp [repairSelect, he]⟩

def repairOutside {N : ℕ} (s : RepairState N) (u : Fin N) : List (Fin N) :=
  (List.finRange N).filter (fun v => decide (v ∈ s.remaining u ∧ v ∉ s.processed))

@[simp] theorem mem_repairOutside {N : ℕ} (s : RepairState N) (u v : Fin N) :
    v ∈ repairOutside s u ↔ v ∈ s.remaining u ∧ v ∉ s.processed := by simp [repairOutside]

def repairPairs {N : ℕ} (s : RepairState N) (u : Fin N) : List (Fin N × Fin N) :=
  (allPairs N).filter (fun e => decide (e.1 < e.2 ∧ e.1 ∈ s.remaining u ∧ e.2 ∈ s.remaining u ∧
    (RepairCertificate.pair e.1 e.2).valid s.known s.processed))

@[simp] theorem mem_repairPairs {N : ℕ} (s : RepairState N) (u : Fin N) (e : Fin N × Fin N) :
    e ∈ repairPairs s u ↔ e.1 < e.2 ∧ e.1 ∈ s.remaining u ∧ e.2 ∈ s.remaining u ∧
      (RepairCertificate.pair e.1 e.2).valid s.known s.processed := by simp [repairPairs]

theorem repairOutside_empty {N : ℕ} (s : RepairState N) (u : Fin N)
    (he : repairOutside s u = []) : s.remaining u ⊆ s.processed := by
  intro v hv
  by_contra ha
  have hm := (mem_repairOutside s u v).mpr ⟨hv, ha⟩
  rw [he] at hm
  simp at hm

theorem repairPairs_empty_chain {N : ℕ} (s : RepairState N) (u : Fin N)
    (hout : repairOutside s u = []) (hp : repairPairs s u = []) :
    ∀ v ∈ s.remaining u, ∀ w ∈ s.remaining u, v ≠ w →
      processedReach s.known s.processed v w ∨ processedReach s.known s.processed w v := by
  intro v hv w hw hne
  by_contra hn
  have hno := not_or.mp hn
  have ha := repairOutside_empty s u hout
  have hex : ∃ e, e ∈ repairPairs s u := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(v, w), (mem_repairPairs s u _).mpr
        ⟨hlt, hv, hw, hne, ha hv, ha hw, hno.1, hno.2⟩⟩
    · exact ⟨(w, v), (mem_repairPairs s u _).mpr
        ⟨hgt, hw, hv, Ne.symm hne, ha hw, ha hv, hno.2, hno.1⟩⟩
  simp [hp] at hex

theorem repairOutside_length {N : ℕ} (s : RepairState N) (u : Fin N) :
    (repairOutside s u).length ≤ N := by
  exact (List.length_filter_le _ _).trans_eq (by simp)

theorem repairPairs_length {N : ℕ} (s : RepairState N) (u : Fin N) :
    (repairPairs s u).length ≤ N ^ 2 := by
  exact (List.length_filter_le _ _).trans_eq (by simp [allPairs, pow_two])

end GeneralizedSorting
