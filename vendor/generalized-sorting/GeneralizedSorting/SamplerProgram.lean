import GeneralizedSorting.BitProgram
import GeneralizedSorting.BoundedExtensionSampler

/-! A concrete bounded-bit program for the extension sampler, with its law and
polynomial bit-consumption bound. Pure arithmetic and data-structure costs
are not included in `bitCount` and remain a machine-time proof obligation.
-/

namespace GeneralizedSorting

def extensionStepProgram {N : ℕ} (Q : Finset (Fin N × Fin N)) (hn : 2 ≤ N)
    (trials : ℕ) (x : Extension Q) : BitProgram (Extension Q) :=
  (boundedUniformProgram (extensionLabelCount N) trials).map (fun value =>
    extensionStep Q ((extensionLabelEquiv N).symm (value.getD (extensionFallback N hn))) x)

theorem extensionStepProgram_law {N : ℕ} (Q : Finset (Fin N × Fin N)) (hn : 2 ≤ N)
    (trials : ℕ) (x : Extension Q) :
    (extensionStepProgram Q hn trials x).law = boundedExtensionKernel Q hn trials x := by
  rw [extensionStepProgram, BitProgram.law_map, boundedUniformProgram_law,
    boundedExtensionKernel, boundedExtensionLabels, fillFailure, PMF.map_comp, PMF.map_comp]
  rfl

theorem extensionStepProgram_bits {N : ℕ} (Q : Finset (Fin N × Fin N)) (hn : 2 ≤ N)
    (trials : ℕ) (x : Extension Q) :
    (extensionStepProgram Q hn trials x).bitCount ≤ trials * rejectionBits (extensionLabelCount N) :=
  ((boundedUniformProgram _ trials).map_bits_le _).trans (boundedUniformProgram_bits _ trials)

def extensionWalkProgram {N : ℕ} (Q : Finset (Fin N × Fin N)) (hn : 2 ≤ N) (trials : ℕ) :
    ℕ → Extension Q → BitProgram (Extension Q)
  | 0, x => .ret x
  | t + 1, x => (extensionWalkProgram Q hn trials t x).bind (extensionStepProgram Q hn trials)

theorem extensionWalkProgram_law {N : ℕ} (Q : Finset (Fin N × Fin N)) (hn : 2 ≤ N)
    (trials t : ℕ) (x : Extension Q) : (extensionWalkProgram Q hn trials t x).law =
      kernelWalk (boundedExtensionKernel Q hn trials) t x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [extensionWalkProgram, BitProgram.law_bind, ih]
    simp_rw [extensionStepProgram_law]
    rfl

theorem extensionWalkProgram_bits {N : ℕ} (Q : Finset (Fin N × Fin N)) (hn : 2 ≤ N)
    (trials t : ℕ) (x : Extension Q) : (extensionWalkProgram Q hn trials t x).bitCount ≤
      t * (trials * rejectionBits (extensionLabelCount N)) := by
  induction t with
  | zero => simp [extensionWalkProgram, BitProgram.bitCount]
  | succ t ih =>
    rw [extensionWalkProgram]
    have h := (extensionWalkProgram Q hn trials t x).bind_bits_le (extensionStepProgram Q hn trials)
      (trials * rejectionBits (extensionLabelCount N)) (extensionStepProgram_bits Q hn trials)
    nlinarith

def extensionSamplerProgram {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (hn : 2 ≤ N) (precision : ℕ) : BitProgram (Extension Q) :=
  extensionWalkProgram Q hn (samplerRetries N precision) (mixingSteps N precision)
    (initialExtension Q inferInstance)

theorem extensionSamplerProgram_law {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (hn : 2 ≤ N) (precision : ℕ) :
    (extensionSamplerProgram Q hn precision).law = boundedExtensionSampler Q hn precision :=
  extensionWalkProgram_law Q hn _ _ _

theorem rejectionBits_le (m : ℕ) : rejectionBits m ≤ m :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.le_of_lt m.lt_two_pow_self)

theorem extensionSamplerProgram_bits {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (hn : 2 ≤ N) (precision : ℕ) :
    (extensionSamplerProgram Q hn precision).bitCount ≤ 4 * precision ^ 3 * N ^ 13 := by
  have hb := extensionWalkProgram_bits Q hn (samplerRetries N precision)
    (mixingSteps N precision) (initialExtension Q inferInstance)
  have hbits := (rejectionBits_le (extensionLabelCount N)).trans (extensionLabelCount_le N)
  have hmul := Nat.mul_le_mul_left (mixingSteps N precision)
    (Nat.mul_le_mul_left (samplerRetries N precision) hbits)
  apply hb.trans
  apply hmul.trans_eq
  simp only [samplerRetries, mixingSteps]
  ring

theorem extensionSamplerProgram_event_bound {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (hn : 2 ≤ N) (precision : ℕ) (hp : 0 < precision)
    (A : Finset (Extension Q)) :
    |eventProbability (extensionSamplerProgram Q hn precision).law A -
      eventProbability (PMF.uniformOfFintype (Extension Q)) A| ≤ 2 * (precision : ℝ)⁻¹ := by
  rw [extensionSamplerProgram_law]
  exact boundedExtensionSampler_event_bound Q hn precision hp A

end GeneralizedSorting
