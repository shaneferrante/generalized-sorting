import GeneralizedSorting.RepairOrder

/-! Public certificate data and the soundness/expiration properties needed by
the repair loop. Correct-incoming membership is used only in proof invariants.
-/

namespace GeneralizedSorting

open Finset

inductive RepairCertificate (N : ℕ) where
  | none
  | single (v : Fin N)
  | pair (v w : Fin N)
  deriving DecidableEq, Fintype

def RepairCertificate.valid {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N)) :
    RepairCertificate N → Prop
  | .none => False
  | .single v => v ∉ A
  | .pair v w => v ≠ w ∧ v ∈ A ∧ w ∈ A ∧ ¬processedReach Q A v w ∧ ¬processedReach Q A w v

instance {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N))
    (c : RepairCertificate N) : Decidable (c.valid Q A) := by
  cases c <;> unfold RepairCertificate.valid <;> infer_instance

def RepairCertificate.sound {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (u : Fin N) : RepairCertificate N → Prop
  | .none => True
  | .single v => v ∈ correctIncoming P h u
  | .pair v w => v ∈ correctIncoming P h u ∧ w ∈ correctIncoming P h u

theorem active_has_no_certificate {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N)) (u : Fin N)
    (ha : RepairActive P h Q A u) (c : RepairCertificate N) (hs : c.sound P h u) :
    ¬c.valid Q A := by
  cases c with
  | none => exact id
  | single v => exact fun hv => hv (ha.1 hs)
  | pair v w =>
    intro hv
    rcases ha.2 v hs.1 w hs.2 hv.1 with ho | ho
    · exact hv.2.2.2.1 ho
    · exact hv.2.2.2.2 ho

theorem exists_uncertified_vertex {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N)) (cert : Fin N → RepairCertificate N)
    (hs : ∀ u, (cert u).sound P h u) (hq : InducedComplete h A Q) (ha : A ≠ univ) :
    ∃ u, u ∉ A ∧ ¬(cert u).valid Q A := by
  obtain ⟨u, hu, hactive⟩ := repair_active_exists P h Q A hq ha
  exact ⟨u, hu, active_has_no_certificate P h Q A u hactive (cert u) (hs u)⟩

theorem processedReach_mono {N : ℕ} {Q R : Finset (Fin N × Fin N)} {A B : Finset (Fin N)}
    (hq : Q ⊆ R) (ha : A ⊆ B) {u v : Fin N} (h : processedReach Q A u v) :
    processedReach R B u v := ⟨h.1, reachableSet_mono hq ha u h.2⟩

/-- Pair endpoints have already been processed when their certificate is stored.
Under that premise, later validity implies earlier validity. -/
theorem certificate_valid_backward {N : ℕ} {Q R : Finset (Fin N × Fin N)}
    {A B : Finset (Fin N)} (hq : Q ⊆ R) (ha : A ⊆ B) (c : RepairCertificate N)
    (hend : ∀ v w, c = .pair v w → v ∈ A ∧ w ∈ A)
    (hv : c.valid R B) : c.valid Q A := by
  cases c with
  | none => exact hv
  | single v => exact fun hva => hv (ha hva)
  | pair v w =>
    have he := hend v w rfl
    exact ⟨hv.1, he.1, he.2,
      fun hr => hv.2.2.2.1 (processedReach_mono hq ha hr),
      fun hr => hv.2.2.2.2 (processedReach_mono hq ha hr)⟩

theorem certificate_expiration_permanent {N : ℕ} {Q R : Finset (Fin N × Fin N)}
    {A B : Finset (Fin N)} (hq : Q ⊆ R) (ha : A ⊆ B) (c : RepairCertificate N)
    (hend : ∀ v w, c = .pair v w → v ∈ A ∧ w ∈ A)
    (hv : ¬c.valid Q A) : ¬c.valid R B :=
  fun hr => hv (certificate_valid_backward hq ha c hend hr)

theorem certificate_valid_induced {N : ℕ} (Q R : Finset (Fin N × Fin N))
    (A : Finset (Fin N)) (he : ∀ u ∈ A, ∀ v ∈ A, (u, v) ∈ Q ↔ (u, v) ∈ R)
    (c : RepairCertificate N) : c.valid Q A ↔ c.valid R A := by
  cases c with
  | none => rfl
  | single v => rfl
  | pair v w =>
    simp only [RepairCertificate.valid, processedReach,
      reachableSet_congr_induced Q R A he]

end GeneralizedSorting
