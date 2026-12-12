import GeneralizedSorting.RepairState
import GeneralizedSorting.QueryAll

/-! Actual legal probe and the truthful state updates for prediction repair. -/

namespace GeneralizedSorting

open Finset

def repairAgree {N : ℕ} (s : RepairState N) (u v : Fin N) : RepairState N :=
  { s with known := insert (v, u) s.known }

def repairReject {N : ℕ} (s : RepairState N) (u v : Fin N) : RepairState N :=
  { s with
    known := insert (u, v) s.known
    remaining := fun x => if x = u then (s.remaining x).erase v else s.remaining x }

theorem repairAgree_invariant {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s) (u v : Fin N)
    (hp : (v, u) ∈ P.arcs) (hb : h.Before v u) : RepairInvariant P h (repairAgree s u v) := by
  constructor
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · exact hb
    · exact hs.truthful e he
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · exact P.legal hp
    · exact hs.legal e he
  · exact hs.remaining_sub
  · exact hs.correct_sub
  · intro x y hp hn; exact mem_insert_of_mem (hs.removed_known x y hp hn)
  · intro x hx y hy; exact mem_insert_of_mem (hs.processed_known x hx y hy)
  · exact hs.certificates_sound

theorem repairReject_remaining_sub {N : ℕ} (s : RepairState N) (u v x : Fin N) :
    (repairReject s u v).remaining x ⊆ s.remaining x := by
  dsimp [repairReject]
  split
  · exact erase_subset _ _
  · exact Subset.rfl

theorem repairReject_invariant {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s) (u v : Fin N)
    (hp : (v, u) ∈ P.arcs) (hb : h.Before u v) : RepairInvariant P h (repairReject s u v) := by
  constructor
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · exact hb
    · exact hs.truthful e he
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · exact (P.legal hp).symm
    · exact hs.legal e he
  · intro x; exact (repairReject_remaining_sub s u v x).trans (hs.remaining_sub x)
  · intro x y hy
    have hmem := hs.correct_sub x hy
    dsimp [repairReject]
    by_cases hx : x = u
    · subst x
      simp only [ite_true, mem_erase]
      refine ⟨?_, hmem⟩
      intro he
      subst y
      exact lt_asymm hb (mem_filter.mp hy).2.2
    · simpa [hx] using hmem
  · intro x y hxy hn
    by_cases hy : y ∈ s.remaining x
    · have he : x = u ∧ y = v := by
        by_cases hx : x = u
        · refine ⟨hx, ?_⟩
          by_contra hyv
          exact hn (by simpa [repairReject, hx, hyv] using hy)
        · exact False.elim (hn (by simp [repairReject, hx, hy]))
      rcases he with ⟨rfl, rfl⟩
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (hs.removed_known x y hxy hy)
  · intro x hx y hy
    exact mem_insert_of_mem (hs.processed_known x hx y (repairReject_remaining_sub s u v x hy))
  · exact hs.certificates_sound

def repairProbe {N : ℕ} {G : Input N} (P : PredictedEdges G) (s : RepairState N)
    (u v : Fin N) : QueryProgram G (RepairState N × Bool) :=
  if hp : (v, u) ∈ P.arcs then
    .ask ⟨v, u, P.legal hp⟩ (fun b => .ret (if b then repairAgree s u v else repairReject s u v, b))
  else .ret (s, false)

theorem repairProbe_queries {N : ℕ} {G : Input N} (P : PredictedEdges G) (s : RepairState N)
    (u v : Fin N) : (repairProbe P s u v).queryCount ≤ 1 := by
  unfold repairProbe
  split <;> simp [QueryProgram.queryCount]

theorem repairProbe_bits {N : ℕ} {G : Input N} (P : PredictedEdges G) (s : RepairState N)
    (u v : Fin N) : (repairProbe P s u v).bitCount = 0 := by
  unfold repairProbe
  split <;> simp [QueryProgram.bitCount]

theorem repairProbe_support {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s) (u v : Fin N)
    (out : RepairState N × Bool)
    (ho : out ∈ ((repairProbe P s u v).law (fun q => q.answer h)).support) :
    RepairInvariant P h out.1 := by
  unfold repairProbe at ho
  split at ho
  next hp =>
    change out ∈ (PMF.pure (if decide (h.rank v < h.rank u) then repairAgree s u v else repairReject s u v,
      decide (h.rank v < h.rank u))).support at ho
    rw [PMF.support_pure, Set.mem_singleton_iff] at ho
    subst out
    by_cases hb : h.rank v < h.rank u
    · simpa [hb] using repairAgree_invariant P h s hs u v hp hb
    · have hne : h.rank u ≠ h.rank v := fun he => (P.legal hp).ne (h.rank.injective he).symm
      have hrev : h.rank u < h.rank v := lt_of_le_of_ne (le_of_not_gt hb) hne
      simpa [hb] using repairReject_invariant P h s hs u v hp hrev
  next hp =>
    change out ∈ (PMF.pure (s, false)).support at ho
    rw [PMF.support_pure, Set.mem_singleton_iff] at ho
    simpa [ho] using hs

end GeneralizedSorting
