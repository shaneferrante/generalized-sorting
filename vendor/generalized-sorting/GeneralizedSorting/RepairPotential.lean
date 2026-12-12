import GeneralizedSorting.CappedRepair

namespace GeneralizedSorting

open Finset
open scoped BigOperators

def remainingTotal {N : ℕ} (s : RepairState N) : ℕ := ∑ u, (s.remaining u).card

def repairPotential {N : ℕ} (s : RepairState N) : ℕ :=
  (N - s.processed.card) * (N ^ 2 + N + 1) + remainingTotal s + (repairEligible s).card

theorem remainingTotal_bound {N : ℕ} (s : RepairState N) : remainingTotal s ≤ N ^ 2 := by
  calc
    _ ≤ ∑ _ : Fin N, N := sum_le_sum (fun u _ => by simpa using (s.remaining u).card_le_univ)
    _ = _ := by simp [pow_two]

theorem repair_phase_bound {N : ℕ} (s : RepairState N) :
    remainingTotal s + (repairEligible s).card ≤ N ^ 2 + N := by
  have h := remainingTotal_bound s
  have he : (repairEligible s).card ≤ N := by simpa using (repairEligible s).card_le_univ
  omega

theorem repairPotential_bound {N : ℕ} (s : RepairState N) : repairPotential s < (N + 1) ^ 3 := by
  have hphase := repair_phase_bound s
  have hmul := Nat.mul_le_mul_right (N ^ 2 + N + 1) (Nat.sub_le N s.processed.card)
  dsimp [repairPotential]
  nlinarith

theorem repairPotential_accept {N : ℕ} (s t : RepairState N) (u : Fin N)
    (hu : u ∉ s.processed) (ha : t.processed = insert u s.processed) :
    repairPotential t < repairPotential s := by
  have hc : t.processed.card = s.processed.card + 1 := by rw [ha, card_insert_of_notMem hu]
  have hn : t.processed.card ≤ N := by simpa using t.processed.card_le_univ
  have hd : N - s.processed.card = N - t.processed.card + 1 := by omega
  have hphase := repair_phase_bound t
  dsimp [repairPotential]
  rw [hd, Nat.add_mul]
  omega

theorem remainingTotal_mono {N : ℕ} (s t : RepairState N)
    (hr : ∀ u, t.remaining u ⊆ s.remaining u) : remainingTotal t ≤ remainingTotal s :=
  sum_le_sum (fun u _ => card_le_card (hr u))

theorem remainingTotal_strict {N : ℕ} (s t : RepairState N)
    (hr : ∀ u, t.remaining u ⊆ s.remaining u) (u v : Fin N)
    (hv : v ∈ s.remaining u) (hn : v ∉ t.remaining u) : remainingTotal t < remainingTotal s := by
  apply sum_lt_sum (fun x _ => card_le_card (hr x))
  refine ⟨u, mem_univ _, card_lt_card ?_⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hr u, ?_⟩
  intro he
  exact hn (he ▸ hv)

theorem repair_valid_independent {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s t : RepairState N) (hs : RepairInvariant P h s) (ht : RepairInvariant P h t)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v)
    (ha : s.processed = t.processed) (c : RepairCertificate N) :
    c.valid s.known s.processed ↔ c.valid t.known t.processed := by
  rw [← ha]
  apply certificate_valid_induced
  intro x hx y hy
  exact (repairInvariant_induced_exact P h s hs hcover hx hy).trans
    (repairInvariant_induced_exact P h t ht hcover (ha ▸ hx) (ha ▸ hy)).symm

theorem repairEligible_equal {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s t : RepairState N) (hs : RepairInvariant P h s) (ht : RepairInvariant P h t)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v)
    (ha : s.processed = t.processed) (hc : s.certificates = t.certificates) :
    repairEligible s = repairEligible t := by
  ext u
  simp only [repairEligible, mem_filter, mem_univ, true_and]
  rw [ha, hc, ← repair_valid_independent P h s t hs ht hcover ha (t.certificates u)]
  rw [ha]

theorem repairPotential_removed {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s t : RepairState N) (hs : RepairInvariant P h s) (ht : RepairInvariant P h t)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v)
    (ha : s.processed = t.processed) (hc : s.certificates = t.certificates)
    (hr : ∀ u, t.remaining u ⊆ s.remaining u) (u v : Fin N)
    (hv : v ∈ s.remaining u) (hn : v ∉ t.remaining u) : repairPotential t < repairPotential s := by
  have he := repairEligible_equal P h s t hs ht hcover ha hc
  have hd := remainingTotal_strict s t hr u v hv hn
  dsimp [repairPotential]
  rw [ha, he]
  omega

theorem repairEligible_erase {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s t : RepairState N) (hs : RepairInvariant P h s) (ht : RepairInvariant P h t)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v)
    (ha : s.processed = t.processed) (u : Fin N)
    (hc : ∀ x, x ≠ u → s.certificates x = t.certificates x)
    (hv : (t.certificates u).valid t.known t.processed) :
    repairEligible t = (repairEligible s).erase u := by
  ext x
  by_cases hx : x = u
  · subst x
    simp [repairEligible, hv]
  · have he := repair_valid_independent P h s t hs ht hcover ha (t.certificates x)
    simp only [repairEligible, mem_erase, mem_filter, mem_univ, true_and]
    rw [hc x hx, ← he]
    rw [ha]
    exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

theorem repairPotential_certified {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s t : RepairState N) (hs : RepairInvariant P h s) (ht : RepairInvariant P h t)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v)
    (ha : s.processed = t.processed) (hr : s.remaining = t.remaining) (u : Fin N)
    (hu : u ∈ repairEligible s) (hc : ∀ x, x ≠ u → s.certificates x = t.certificates x)
    (hv : (t.certificates u).valid t.known t.processed) : repairPotential t < repairPotential s := by
  have he := repairEligible_erase P h s t hs ht hcover ha u hc hv
  have hpos := card_pos.mpr ⟨u, hu⟩
  have htots : remainingTotal s = remainingTotal t := by simp only [remainingTotal, hr]
  dsimp [repairPotential]
  rw [ha, htots, he, card_erase_of_mem hu]
  omega

end GeneralizedSorting
