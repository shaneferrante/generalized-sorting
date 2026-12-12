import GeneralizedSorting.RepairSelection

namespace GeneralizedSorting

open Finset

theorem repairProbe_true {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (u v : Fin N) (out : RepairState N × Bool)
    (ho : out ∈ ((repairProbe P s u v).law (fun q => q.answer h)).support) (hb : out.2 = true) :
    out.1 = repairAgree s u v ∧ v ∈ correctIncoming P h u := by
  unfold repairProbe at ho
  split at ho
  next hp =>
    change out ∈ (PMF.pure (if decide (h.rank v < h.rank u) then repairAgree s u v else repairReject s u v,
      decide (h.rank v < h.rank u))).support at ho
    rw [PMF.support_pure, Set.mem_singleton_iff] at ho
    subst out
    have hbefore : h.rank v < h.rank u := of_decide_eq_true hb
    exact ⟨by simp [hbefore], mem_filter.mpr ⟨mem_univ _, hp, hbefore⟩⟩
  next hp =>
    change out ∈ (PMF.pure (s, false)).support at ho
    rw [PMF.support_pure, Set.mem_singleton_iff] at ho
    simp [ho] at hb

theorem repairProbe_false {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (u v : Fin N) (hp : (v, u) ∈ P.arcs) (out : RepairState N × Bool)
    (ho : out ∈ ((repairProbe P s u v).law (fun q => q.answer h)).support) (hb : out.2 = false) :
    out.1 = repairReject s u v ∧ h.Before u v := by
  simp only [repairProbe, dif_pos hp, QueryProgram.law] at ho
  rw [PMF.support_pure, Set.mem_singleton_iff] at ho
  subst out
  have hn : ¬ h.rank v < h.rank u := of_decide_eq_false hb
  have hne : h.rank u ≠ h.rank v := fun he => (P.legal hp).ne (h.rank.injective he).symm
  exact ⟨by simp [Query.answer, hn], lt_of_le_of_ne (le_of_not_gt hn) hne⟩

theorem repairProbe_monotone {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (u v : Fin N) (out : RepairState N × Bool)
    (ho : out ∈ ((repairProbe P s u v).law (fun q => q.answer h)).support) :
    out.1.processed = s.processed ∧ s.known ⊆ out.1.known ∧
      (∀ x, out.1.remaining x ⊆ s.remaining x) := by
  by_cases hp : (v, u) ∈ P.arcs
  · cases hb : out.2 with
    | false =>
      rw [(repairProbe_false P h s u v hp out ho hb).1]
      exact ⟨rfl, subset_insert _ _, repairReject_remaining_sub s u v⟩
    | true =>
      rw [(repairProbe_true P h s u v out ho hb).1]
      exact ⟨rfl, subset_insert _ _, fun _ => Subset.rfl⟩
  · simp only [repairProbe, dif_neg hp, QueryProgram.law] at ho
    rw [PMF.support_pure, Set.mem_singleton_iff] at ho
    subst out
    exact ⟨rfl, Subset.rfl, fun _ => Subset.rfl⟩

theorem repairProbe_certificates {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (u v : Fin N) (out : RepairState N × Bool)
    (ho : out ∈ ((repairProbe P s u v).law (fun q => q.answer h)).support) :
    out.1.certificates = s.certificates := by
  by_cases hp : (v, u) ∈ P.arcs
  · cases hb : out.2 with
    | false => rw [(repairProbe_false P h s u v hp out ho hb).1]; rfl
    | true => rw [(repairProbe_true P h s u v out ho hb).1]; rfl
  · simp only [repairProbe, dif_neg hp, QueryProgram.law] at ho
    rw [PMF.support_pure, Set.mem_singleton_iff] at ho
    subst out
    rfl

end GeneralizedSorting
