import GeneralizedSorting.BucketInvariant

namespace GeneralizedSorting

open Finset

theorem bucketIterate_invariant {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (initial : Finset (Fin N × Fin N)) (T R confidence Du Dv fuel : ℕ) (h : HiddenOrder G)
    (s : BucketState N) (hs : BucketInvariant h initial T s) (out : BucketState N)
    (ho : out ∈ ((bucketIterate entry T R confidence Du Dv fuel s).law (fun q => q.answer h)).support) :
    s.known ⊆ out.known ∧ BucketInvariant h initial T out := by
  induction fuel generalizing s out with
  | zero =>
    simp only [bucketIterate, QueryProgram.law, PMF.mem_support_pure_iff] at ho
    subst out
    exact ⟨Subset.rfl, hs⟩
  | succ fuel ih =>
    rw [bucketIterate, QueryProgram.law_bind] at ho
    obtain ⟨mid, hm, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    have hmid := bucketStep_invariant entry initial T R confidence Du Dv h s hs mid hm
    have hout := ih mid hmid.2 out ho
    exact ⟨hmid.1.trans hout.1, hout.2⟩

theorem bucketFinalize_invariant {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (initial : Finset (Fin N × Fin N)) (T : ℕ) (s : BucketState N)
    (hs : BucketInvariant h initial T s) : BucketInvariant h initial T (bucketFinalize s) := by
  unfold bucketFinalize
  cases s.status with
  | running => exact bucketInvariant_update_known h initial T s hs _ hs.known (Subset.refl _) _
  | failed => exact hs
  | finished => exact hs

@[simp] theorem bucketFinalize_known {N : ℕ} (s : BucketState N) :
    (bucketFinalize s).known = s.known := by cases hs : s.status <;> simp [bucketFinalize, hs]

theorem processBucketProgram_support_invariant {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (T R confidence Du Dv : ℕ) (h : HiddenOrder G)
    (hQ : Compatible Q h.rank) (out : BucketState N)
    (ho : out ∈ ((processBucketProgram entry P Q T R confidence Du Dv).law (fun q => q.answer h)).support) :
    Q ⊆ out.known ∧ BucketInvariant h P T out := by
  rw [processBucketProgram, QueryProgram.law_map] at ho
  obtain ⟨raw, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have hi := bucketIterate_invariant entry P T R confidence Du Dv _ h (bucketInitial P Q)
    (bucketInitial_invariant h P Q T hQ) raw hr
  exact ⟨by simpa [bucketInitial] using hi.1, bucketFinalize_invariant h P T raw hi.2⟩

theorem bucketExpanded_card_gain {N : ℕ} (s : BucketState N) (e : Fin N × Fin N)
    (out : Finset (Fin N × Fin N) × Finset (Fin N × Fin N)) (T : ℕ)
    (hsub : out.2 ⊆ s.core) (hgain : T ≤ 2 * out.2.card) :
    T + 2 * (bucketExpanded s e out).core.card ≤ 2 * s.core.card := by
  have hc : out.2.card ≤ (s.core ∩ insert e out.2).card := card_le_card (by
    intro x hx; exact mem_inter.mpr ⟨hsub hx, mem_insert_of_mem hx⟩)
  have hsum := card_sdiff_add_card_inter s.core (insert e out.2)
  change T + 2 * (s.core \ insert e out.2).card ≤ _
  omega

end GeneralizedSorting
