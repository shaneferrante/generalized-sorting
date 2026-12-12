import GeneralizedSorting.RepairPotential

namespace GeneralizedSorting

open Finset

theorem repairReject_progress {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (u v : Fin N)
    (hv : v ∈ s.remaining u) (hb : h.Before u v) :
    repairPotential (repairReject s u v) < repairPotential s := by
  have hp := (mem_filter.mp (hs.remaining_sub u hv)).2
  exact repairPotential_removed P h s _ hs (repairReject_invariant P h s hs u v hp hb)
    hcover rfl rfl (repairReject_remaining_sub s u v) u v hv (by simp [repairReject])

theorem repairSingleAction_progress {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (u v : Fin N)
    (hu : u ∈ repairEligible s) (hv : v ∈ repairOutside s u) (out : RepairState N)
    (ho : out ∈ ((repairSingleAction P s u v).law (fun q => q.answer h)).support) :
    repairPotential out < repairPotential s := by
  have hout := repairSingleAction_support P h s hs u v out ho
  obtain ⟨hmem, haway⟩ := (mem_repairOutside s u v).mp hv
  rw [repairSingleAction, QueryProgram.law_map] at ho
  obtain ⟨mid, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  cases hb : mid.2 with
  | false =>
    have hp := (mem_filter.mp (hs.remaining_sub u hmem)).2
    obtain ⟨he, hrev⟩ := repairProbe_false P h s u v hp mid hm hb
    simpa [hb, he] using repairReject_progress P h s hs hcover u v hmem hrev
  | true =>
    have he := (repairProbe_true P h s u v mid hm hb).1
    simp only [hb, ↓reduceIte] at hout ⊢
    apply repairPotential_certified P h s _ hs hout hcover
      (by simp [he, repairAgree, repairStore]) (by simp [he, repairAgree, repairStore]) u hu
    · intro x hx; simp [he, repairStore, repairAgree, hx]
    · simpa [he, repairStore, repairAgree, RepairCertificate.valid] using haway

theorem repairMaximumAction_progress {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (u v : Fin N)
    (hu : u ∉ s.processed) (hmax : repairMaximum s.known s.processed (s.remaining u) = some v)
    (out : RepairState N)
    (ho : out ∈ ((repairMaximumAction P s u v).law (fun q => q.answer h)).support) :
    repairPotential out < repairPotential s := by
  have hv := (repairMaximum_spec s.known s.processed (s.remaining u) hmax).1
  rw [repairMaximumAction, QueryProgram.law_map] at ho
  obtain ⟨mid, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  cases hb : mid.2 with
  | false =>
    have hp := (mem_filter.mp (hs.remaining_sub u hv)).2
    obtain ⟨he, hrev⟩ := repairProbe_false P h s u v hp mid hm hb
    simpa [hb, he] using repairReject_progress P h s hs hcover u v hv hrev
  | true =>
    have he := (repairProbe_true P h s u v mid hm hb).1
    simp only [↓reduceIte]
    exact repairPotential_accept s _ u hu (by simp [repairAccept, he, repairAgree])

theorem repairPairAction_progress {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (u v w : Fin N)
    (hu : u ∈ repairEligible s) (hpair : (v, w) ∈ repairPairs s u) (out : RepairState N)
    (ho : out ∈ ((repairPairAction P s u v w).law (fun q => q.answer h)).support) :
    repairPotential out < repairPotential s := by
  have hout := repairPairAction_support P h s hs u v w out ho
  obtain ⟨hlt, hv, hw, hvalid⟩ := (mem_repairPairs s u (v, w)).mp hpair
  have hpv := (mem_filter.mp (hs.remaining_sub u hv)).2
  have hpw := (mem_filter.mp (hs.remaining_sub u hw)).2
  rw [repairPairAction, QueryProgram.law_bind] at ho
  obtain ⟨first, hf, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
  rw [QueryProgram.law_map] at ho
  obtain ⟨second, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have hfi := repairProbe_support P h s hs u v first hf
  have hti := repairProbe_support P h first.1 hfi u w second ht
  have hfm := repairProbe_monotone P h s u v first hf
  have htm := repairProbe_monotone P h first.1 u w second ht
  cases hb : first.2 with
  | false =>
    have he := (repairProbe_false P h s u v hpv first hf hb).1
    simp only [hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hout ⊢
    apply repairPotential_removed P h s second.1 hs hti hcover
      (htm.1.trans hfm.1).symm
      ((repairProbe_certificates P h first.1 u w second ht).trans
        (repairProbe_certificates P h s u v first hf)).symm
      (fun x => (htm.2.2 x).trans (hfm.2.2 x)) u v hv
    intro hm
    have hm' := htm.2.2 u hm
    simp [he, repairReject] at hm'
  | true =>
    have he := (repairProbe_true P h s u v first hf hb).1
    cases hb' : second.2 with
    | false =>
      have he' := (repairProbe_false P h first.1 u w hpw second ht hb').1
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      apply repairPotential_removed P h s second.1 hs hti hcover
        (htm.1.trans hfm.1).symm
        ((repairProbe_certificates P h first.1 u w second ht).trans
          (repairProbe_certificates P h s u v first hf)).symm
        (fun x => (htm.2.2 x).trans (hfm.2.2 x)) u w hw
      simp [he', repairReject]
    | true =>
      have he' := (repairProbe_true P h first.1 u w second ht hb').1
      simp only [hb, hb', Bool.and_self, ↓reduceIte] at hout ⊢
      apply repairPotential_certified P h s _ hs hout hcover
        (by simp [he, he', repairAgree, repairStore]) (by simp [he, he', repairAgree, repairStore]) u hu
      · intro x hx; simp [he, he', repairAgree, repairStore, hx]
      · have hi := (repair_valid_independent P h s _ hs hout hcover
          (by simp [he, he', repairAgree, repairStore]) (.pair v w)).mp hvalid
        simpa [repairStore] using hi

end GeneralizedSorting
