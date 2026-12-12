import GeneralizedSorting.FiniteClosure

/-! Processed-subgraph semantics for prediction repair. The executable closure
takes only public known arcs and the processed set. Hidden order appears solely
in the specifications. This supplies part of the LRSZ Algorithm 1 invariants;
it does not yet implement the randomized repair loop or its record bound.
-/

namespace GeneralizedSorting

open Finset

theorem reachableSet_congr_induced {N : ℕ} (Q R : Finset (Fin N × Fin N))
    (A : Finset (Fin N))
    (he : ∀ u ∈ A, ∀ v ∈ A, (u, v) ∈ Q ↔ (u, v) ∈ R) (u : Fin N) :
    reachableSet Q A u = reachableSet R A u := by
  have hsub : ∀ Q R : Finset (Fin N × Fin N),
      (∀ u ∈ A, ∀ v ∈ A, (u, v) ∈ Q → (u, v) ∈ R) →
      reachableSet Q A u ⊆ reachableSet R A u := by
    intro Q R he v hv
    have h := reachableSet_induction Q A u
      (fun w => w ∈ A ∧ w ∈ reachableSet R A u)
      (fun hu => ⟨hu, reachableSet_self R A hu⟩)
      (fun x y hx hy hxy => ⟨hy, reachableSet_closed R A hx.2 hy (he x hx.1 y hy hxy)⟩) hv
    exact h.2
  exact Subset.antisymm (hsub Q R (fun x hx y hy => (he x hx y hy).mp))
    (hsub R Q (fun x hx y hy => (he x hx y hy).mpr))

def InducedComplete {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (A : Finset (Fin N)) (Q : Finset (Fin N × Fin N)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → h.Before u v → (u, v) ∈ Q

theorem reachableSet_interval {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (A : Finset (Fin N)) (Q : Finset (Fin N × Fin N)) (hQ : InducedComplete h A Q)
    {u v : Fin N} (huv : h.rank u ≤ h.rank v)
    (hA : ∀ w, h.rank u ≤ h.rank w → h.rank w ≤ h.rank v → w ∈ A) :
    v ∈ reachableSet Q A u := by
  have hu : u ∈ A := hA u le_rfl huv
  have walk : ∀ k, ∀ hk : k < N, (h.rank u).val ≤ k → k ≤ (h.rank v).val →
      h.rank.symm ⟨k, hk⟩ ∈ reachableSet Q A u := by
    intro k
    induction k with
    | zero =>
      intro hk hlow _
      have he : h.rank.symm ⟨0, hk⟩ = u := by
        apply h.rank.injective
        simp only [Equiv.apply_symm_apply]
        apply Fin.ext
        change 0 = (h.rank u).val
        omega
      rw [he]
      exact reachableSet_self Q A hu
    | succ k ih =>
      intro hk hlow hhigh
      by_cases heq : (h.rank u).val = k + 1
      · have he : h.rank.symm ⟨k + 1, hk⟩ = u := by
          apply h.rank.injective
          simp only [Equiv.apply_symm_apply]
          exact Fin.ext heq.symm
        rw [he]
        exact reachableSet_self Q A hu
      · have hk' : k < N := by omega
        have hlow' : (h.rank u).val ≤ k := by omega
        have hi := ih hk' hlow' (by omega)
        have hx : h.rank.symm ⟨k, hk'⟩ ∈ A := by
          apply hA
          · simpa using hlow'
          · simp only [Equiv.apply_symm_apply, Fin.le_def]; omega
        have hy : h.rank.symm ⟨k + 1, hk⟩ ∈ A := by
          apply hA
          · simpa using hlow
          · simpa using hhigh
        apply reachableSet_closed Q A hi hy
        apply hQ _ hx _ hy
        · apply h.consecutive
          simp
        · simp [HiddenOrder.Before]
  simpa using walk (h.rank v).val (h.rank v).isLt huv (le_refl _)

def correctIncoming {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (u : Fin N) : Finset (Fin N) := univ.filter (fun v => (v, u) ∈ P.arcs ∧ h.Before v u)

def RepairActive {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N)) (u : Fin N) : Prop :=
  correctIncoming P h u ⊆ A ∧
  ∀ v ∈ correctIncoming P h u, ∀ w ∈ correctIncoming P h u,
    v ≠ w → processedReach Q A v w ∨ processedReach Q A w v

theorem repair_active_exists {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N))
    (hQ : InducedComplete h A Q) (hA : A ≠ univ) :
    ∃ u, u ∉ A ∧ RepairActive P h Q A u := by
  have hc : (univ \ A).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    have hs : univ ⊆ A := sdiff_eq_empty_iff_subset.mp he
    exact hA (Subset.antisymm (subset_univ _) hs)
  obtain ⟨u, hu, hmin⟩ := (univ \ A).exists_min_image h.rank hc
  have hprefix : ∀ v, h.rank v < h.rank u → v ∈ A := by
    intro v hv
    by_contra hva
    exact (not_lt_of_ge (hmin v (mem_sdiff.mpr ⟨mem_univ _, hva⟩))) hv
  refine ⟨u, (mem_sdiff.mp hu).2, ?_, ?_⟩
  · intro v hv
    exact hprefix v (mem_filter.mp hv).2.2
  · intro v hv w hw hne
    have hvu := (mem_filter.mp hv).2.2
    have hwu := (mem_filter.mp hw).2.2
    rcases lt_or_gt_of_ne (fun he => hne (h.rank.injective he)) with hvw | hwv
    · left
      refine ⟨hne, reachableSet_interval h A Q hQ (le_of_lt hvw) ?_⟩
      intro x _ hx
      exact hprefix x (hx.trans_lt hwu)
    · right
      refine ⟨Ne.symm hne, reachableSet_interval h A Q hQ (le_of_lt hwv) ?_⟩
      intro x _ hx
      exact hprefix x (hx.trans_lt hvu)

end GeneralizedSorting
