import GeneralizedSorting.RejectionError
import GeneralizedSorting.WeightedDrift

/-! An explicit finite-label encoding and its bounded fair-bit generator.
The equivalence uses finite prefix sums and integer division, not permutation
enumeration or a noncomputable choice of enumeration.
-/

namespace GeneralizedSorting

def extensionLabelCount (N : ℕ) : ℕ := chainMass N * 2

def extensionLabelEquiv (N : ℕ) : ExtensionChoice N ≃ Fin (extensionLabelCount N) :=
  (Equiv.prodCongr finSigmaFinEquiv finTwoEquiv.symm).trans finProdFinEquiv

theorem extensionLabelCount_pos (N : ℕ) (hn : 2 ≤ N) : 0 < extensionLabelCount N :=
  Nat.mul_pos (chainMass_pos N hn) (by decide)

theorem extensionLabelCount_le (N : ℕ) : extensionLabelCount N ≤ 2 * N ^ 3 := by
  unfold extensionLabelCount
  have h := chainMass_le_cube N
  omega

def extensionFallback (N : ℕ) (hn : 2 ≤ N) : Fin (extensionLabelCount N) :=
  ⟨0, extensionLabelCount_pos N hn⟩

noncomputable def boundedExtensionLabels (N : ℕ) (hn : 2 ≤ N) (trials : ℕ) :
    PMF (ExtensionChoice N) :=
  (fillFailure (boundedUniform (extensionLabelCount N) trials) (extensionFallback N hn)).map
    (extensionLabelEquiv N).symm

theorem eventProbability_map_preimage {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (p : PMF α) (f : α → β) (A : Finset β) :
    eventProbability (p.map f) A = eventProbability p (Finset.univ.filter (fun a => f a ∈ A)) := by
  rw [eventProbability, finiteExpect_map]
  simp [eventProbability]

theorem boundedExtensionLabels_event_error (N : ℕ) (hn : 2 ≤ N) (trials : ℕ)
    [Nonempty (ExtensionChoice N)] (A : Finset (ExtensionChoice N)) :
    |eventProbability (boundedExtensionLabels N hn trials) A -
      eventProbability (PMF.uniformOfFintype (ExtensionChoice N)) A| ≤ (1 / 2 : ℝ) ^ trials := by
  classical
  letI : NeZero (extensionLabelCount N) := ⟨Nat.ne_of_gt (extensionLabelCount_pos N hn)⟩
  rw [boundedExtensionLabels]
  rw [← uniform_map_equiv (extensionLabelEquiv N).symm]
  rw [eventProbability_map_preimage, eventProbability_map_preimage]
  exact boundedUniform_event_error (extensionLabelCount N) trials (extensionFallback N hn) _

theorem boundedExtensionLabels_test_error (N : ℕ) (hn : 2 ≤ N) (trials : ℕ)
    [Nonempty (ExtensionChoice N)] (f : ExtensionChoice N → ℝ)
    (hf : ∀ c, 0 ≤ f c ∧ f c ≤ 1) :
    |finiteExpect (boundedExtensionLabels N hn trials) f -
      finiteExpect (PMF.uniformOfFintype (ExtensionChoice N)) f| ≤ (1 / 2 : ℝ) ^ trials := by
  letI : NeZero (extensionLabelCount N) := ⟨Nat.ne_of_gt (extensionLabelCount_pos N hn)⟩
  rw [boundedExtensionLabels, ← uniform_map_equiv (extensionLabelEquiv N).symm]
  rw [finiteExpect_map, finiteExpect_map]
  exact (fillFailure_test_error _ (boundedUniform_equal_success _ trials)
    (extensionFallback N hn) _ (fun c => hf _)).trans
      (boundedUniform_failure _ trials (extensionLabelCount_pos N hn))

end GeneralizedSorting
