import GeneralizedSorting.ExtensionMixing
import GeneralizedSorting.InitialExtension

/-! Public-input approximate extension sampling in finite-uniform-choice
semantics. Realization by bounded fair bits and machine costs remain explicit
separate obligations; no assumed sampler theorem is used here.
-/

namespace GeneralizedSorting

noncomputable def extensionSampler {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (hn : 2 ≤ N) (precision : ℕ) : PMF (Extension Q) := by
  letI : Nonempty (ExtensionChoice N) := ⟨extensionChoiceDefault N hn⟩
  exact extensionWalk Q (mixingSteps N precision) (initialExtension Q inferInstance)

theorem extensionSampler_event_bound {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (hn : 2 ≤ N) (precision : ℕ) (hp : 0 < precision)
    (A : Finset (Extension Q)) :
    |eventProbability (extensionSampler Q hn precision) A -
      eventProbability (PMF.uniformOfFintype (Extension Q)) A| ≤ (precision : ℝ)⁻¹ := by
  letI : Nonempty (ExtensionChoice N) := ⟨extensionChoiceDefault N hn⟩
  exact extensionWalk_polynomial_mixing Q hn precision hp (initialExtension Q inferInstance) A

end GeneralizedSorting
