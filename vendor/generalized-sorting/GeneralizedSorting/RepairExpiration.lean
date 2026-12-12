import GeneralizedSorting.RepairHistory

/-! Fixed expiration times along the analysis-only canonical insertion schedule.
Pair expiration ignores whether endpoints have been inserted; the equivalence
with certificate validity explicitly requires that birth condition. -/

namespace GeneralizedSorting
open Finset

def RepairCertificate.expired {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N)) :
    RepairCertificate N → Prop
  | .none => True
  | .single v => v ∈ A
  | .pair v w => v = w ∨ processedReach Q A v w ∨ processedReach Q A w v

theorem certificate_expired_mono {N : ℕ} {Q R : Finset (Fin N × Fin N)}
    {A B : Finset (Fin N)} (hq : Q ⊆ R) (ha : A ⊆ B) (c : RepairCertificate N)
    (hc : c.expired Q A) : c.expired R B := by
  cases c with
  | none => trivial
  | single v => exact ha hc
  | pair v w => exact hc.imp_right (Or.imp (processedReach_mono hq ha) (processedReach_mono hq ha))

theorem certificate_valid_iff_not_expired {N : ℕ} (Q : Finset (Fin N × Fin N))
    (A : Finset (Fin N)) (c : RepairCertificate N)
    (hend : ∀ v w, c = .pair v w → v ∈ A ∧ w ∈ A) :
    c.valid Q A ↔ ¬c.expired Q A := by
  cases c with
  | none => simp [RepairCertificate.valid, RepairCertificate.expired]
  | single v => rfl
  | pair v w =>
    have he := hend v w rfl
    simp [RepairCertificate.valid, RepairCertificate.expired, he.1, he.2]

theorem repairSchedule_mono {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) : Monotone (repairSchedule P h) :=
  monotone_nat_of_le_succ (repairSchedule_subset_succ P h)

theorem certificate_expired_full {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (c : RepairCertificate N) : c.expired (repairTruth h) univ := by
  cases c with
  | none => trivial
  | single v => exact mem_univ _
  | pair v w =>
    by_cases he : v = w
    · exact Or.inl he
    · apply Or.inr
      rcases lt_or_gt_of_ne (fun hx => he (h.rank.injective hx)) with hvw | hwv
      · exact Or.inl ⟨he, reachableSet_interval h univ (repairTruth h) (repairTruth_complete h univ)
          (le_of_lt hvw) (fun _ _ _ => mem_univ _)⟩
      · exact Or.inr ⟨Ne.symm he, reachableSet_interval h univ (repairTruth h) (repairTruth_complete h univ)
          (le_of_lt hwv) (fun _ _ _ => mem_univ _)⟩

theorem repair_expiration_exists {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (c : RepairCertificate N) :
    ∃ k, c.expired (repairTruth h) (repairSchedule P h k) :=
  ⟨N, by rw [repairSchedule_full]; exact certificate_expired_full h c⟩

noncomputable def repairExpiry {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (c : RepairCertificate N) : ℕ := by
  classical
  exact Nat.find (repair_expiration_exists P h c)

theorem repairExpiry_le_iff {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (c : RepairCertificate N) (k : ℕ) :
    repairExpiry P h c ≤ k ↔ c.expired (repairTruth h) (repairSchedule P h k) := by
  classical
  constructor
  · intro hk
    exact certificate_expired_mono Subset.rfl (repairSchedule_mono P h hk) c
      (Nat.find_spec (repair_expiration_exists P h c))
  · exact Nat.find_min' (repair_expiration_exists P h c)

theorem repairExpiry_le_vertices {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (c : RepairCertificate N) : repairExpiry P h c ≤ N := by
  rw [repairExpiry_le_iff, repairSchedule_full]
  exact certificate_expired_full h c

theorem repair_certificate_truth {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (c : RepairCertificate N) :
    c.valid s.known s.processed ↔ c.valid (repairTruth h) s.processed :=
  certificate_valid_induced s.known (repairTruth h) s.processed
    (fun u hu v hv => (repairInvariant_induced_exact P h s hs hcover hu hv).trans
      (mem_repairTruth h u v).symm) c

/-- Every reachable certificate has a fixed expiration stage. Pair endpoints
must already be processed; before birth, non-expiration alone is insufficient. -/
theorem repair_reachable_certificate_expiry {N : ℕ} {G : Input N} {P : PredictedEdges G}
    {h : HiddenOrder G} {trials : ℕ} {s : RepairState N} (hr : RepairReachable P h trials s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (c : RepairCertificate N)
    (hend : ∀ v w, c = .pair v w → v ∈ s.processed ∧ w ∈ s.processed) :
    c.valid s.known s.processed ↔ s.processed.card < repairExpiry P h c := by
  rw [repair_certificate_truth P h s hr.invariant hcover c,
    certificate_valid_iff_not_expired _ _ c hend]
  have he := repairExpiry_le_iff P h c s.processed.card
  rw [← hr.schedule hcover] at he
  exact he.not.symm.trans not_le

end GeneralizedSorting
