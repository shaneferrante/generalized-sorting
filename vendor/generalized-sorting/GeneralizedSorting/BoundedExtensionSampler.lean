import GeneralizedSorting.BoundedLabels
import GeneralizedSorting.KernelPerturbation
import GeneralizedSorting.ExtensionSampler

/-! Approximate extension sampling with finite retry caps for every random label.
The law is expressed by sequential fair-bit binds; machine-cost verification
and a concrete bit-tape evaluator remain separate from these probability laws.
-/

namespace GeneralizedSorting

noncomputable def boundedExtensionKernel {N : ℕ} (Q : Finset (Fin N × Fin N))
    (hn : 2 ≤ N) (trials : ℕ) (x : Extension Q) : PMF (Extension Q) :=
  (boundedExtensionLabels N hn trials).map (fun c => extensionStep Q c x)

theorem boundedExtensionKernel_test_error {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (hn : 2 ≤ N) (trials : ℕ)
    (x : Extension Q) (f : Extension Q → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    |finiteExpect (boundedExtensionKernel Q hn trials x) f -
      finiteExpect (extensionKernel Q x) f| ≤ (1 / 2 : ℝ) ^ trials := by
  rw [boundedExtensionKernel, extensionKernel, finiteExpect_map, finiteExpect_map]
  exact boundedExtensionLabels_test_error N hn trials _ (fun c => hf _)

theorem boundedExtensionWalk_error {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (hn : 2 ≤ N) (trials t : ℕ)
    (x : Extension Q) (A : Finset (Extension Q)) :
    |eventProbability (kernelWalk (boundedExtensionKernel Q hn trials) t x) A -
      eventProbability (extensionWalk Q t x) A| ≤ (t : ℝ) * (1 / 2 : ℝ) ^ trials := by
  rw [extensionWalk_eq_kernelWalk]
  apply kernelWalk_perturbation _ _ _ (boundedExtensionKernel_test_error Q hn trials)
  intro y
  dsimp
  split_ifs <;> norm_num

def samplerRetries (N precision : ℕ) : ℕ := 2 * precision * mixingSteps N precision

theorem retry_error_scaled (precision t : ℕ) (hp : 0 < precision) :
    (t : ℝ) * (1 / 2 : ℝ) ^ (2 * precision * t) ≤ (precision : ℝ)⁻¹ := by
  have hg := geometric_reciprocal_bound (1 / 2 : ℝ) (by norm_num) (2 * precision * t)
  have hz : 0 ≤ (1 / 2 : ℝ) ^ (2 * precision * t) := by positivity
  have hp0 : (0 : ℝ) < precision := by exact_mod_cast hp
  norm_num at hg
  rw [inv_eq_one_div]
  apply (le_div_iff₀ hp0).mpr
  nlinarith

noncomputable def boundedExtensionSampler {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (hn : 2 ≤ N) (precision : ℕ) : PMF (Extension Q) :=
  kernelWalk (boundedExtensionKernel Q hn (samplerRetries N precision))
    (mixingSteps N precision) (initialExtension Q inferInstance)

theorem boundedExtensionSampler_event_bound {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (hn : 2 ≤ N) (precision : ℕ) (hp : 0 < precision)
    (A : Finset (Extension Q)) :
    |eventProbability (boundedExtensionSampler Q hn precision) A -
      eventProbability (PMF.uniformOfFintype (Extension Q)) A| ≤ 2 * (precision : ℝ)⁻¹ := by
  letI : Nonempty (ExtensionChoice N) := ⟨extensionChoiceDefault N hn⟩
  have ha := boundedExtensionWalk_error Q hn (samplerRetries N precision)
    (mixingSteps N precision) (initialExtension Q inferInstance) A
  have hb := extensionSampler_event_bound Q hn precision hp A
  have hr := retry_error_scaled precision (mixingSteps N precision) hp
  have ht := abs_sub_le
    (eventProbability (boundedExtensionSampler Q hn precision) A)
    (eventProbability (extensionSampler Q hn precision) A)
    (eventProbability (PMF.uniformOfFintype (Extension Q)) A)
  change |eventProbability (boundedExtensionSampler Q hn precision) A -
    eventProbability (extensionSampler Q hn precision) A| ≤
      (mixingSteps N precision : ℝ) * (1 / 2 : ℝ) ^ samplerRetries N precision at ha
  change (mixingSteps N precision : ℝ) * (1 / 2 : ℝ) ^ samplerRetries N precision ≤
    (precision : ℝ)⁻¹ at hr
  linarith

end GeneralizedSorting
