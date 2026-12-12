import GeneralizedSorting.SampleMiss

/-! Bounded-bit implementation of the paid-test sampling schedule. Rejection
fallback is accounted for in the hit probability; it is not called exact uniform.
The indices are drawn before queries, so the sample domain remains frozen.
-/

namespace GeneralizedSorting

def testDrawProgram (m R : ℕ) (fallback : Fin m) : BitProgram (Fin m) :=
  (boundedUniformProgram m (Nat.clog 2 R)).map (fun value => value.getD fallback)

theorem testDrawProgram_law (m R : ℕ) (fallback : Fin m) :
    (testDrawProgram m R fallback).law = fillFailure (boundedUniform m (Nat.clog 2 R)) fallback := by
  rw [testDrawProgram, BitProgram.law_map, boundedUniformProgram_law]
  rfl

theorem testDrawProgram_density (m R : ℕ) [NeZero m] (fallback : Fin m) (hR : 0 < R)
    (A : Finset (Fin m)) (hdensity : 2 ≤ (R : ℝ) * eventProbability (PMF.uniformOfFintype (Fin m)) A) :
    1 ≤ (R : ℝ) * eventProbability (testDrawProgram m R fallback).law A := by
  have h := boundedUniform_event_error m (Nat.clog 2 R) fallback A
  rw [← testDrawProgram_law] at h
  have herr := h.trans (half_pow_clog_le R hR)
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hlo := (abs_le.mp herr).1
  have hmul := mul_le_mul_of_nonneg_left hlo (le_of_lt hR0)
  have heq : (R : ℝ) * (R : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hR0)
  nlinarith

def testIndicesProgram (m R confidence : ℕ) (fallback : Fin m) :
    BitProgram (Fin (R * Nat.clog 2 confidence) → Fin m) :=
  sampleVectorProgram (testDrawProgram m R fallback) (R * Nat.clog 2 confidence)

theorem testIndicesProgram_miss (m R confidence : ℕ) [NeZero m] (fallback : Fin m)
    (hR : 0 < R) (hc : 0 < confidence) (A : Finset (Fin m))
    (hdensity : 2 ≤ (R : ℝ) * eventProbability (PMF.uniformOfFintype (Fin m)) A) :
    eventProbability (testIndicesProgram m R confidence fallback).law
      (missEvent A (R * Nat.clog 2 confidence)) ≤ (confidence : ℝ)⁻¹ := by
  rw [testIndicesProgram, sampleVectorProgram_law]
  exact sampleVector_miss_logarithmic _ A R confidence hc
    (testDrawProgram_density m R fallback hR A hdensity)

theorem testIndicesProgram_bits (m R confidence : ℕ) (fallback : Fin m) :
    (testIndicesProgram m R confidence fallback).bitCount ≤
      R * Nat.clog 2 confidence * (Nat.clog 2 R * rejectionBits m) := by
  apply (sampleVectorProgram_bits _ _).trans
  apply Nat.mul_le_mul_left
  exact ((boundedUniformProgram _ _).map_bits_le _).trans (boundedUniformProgram_bits _ _)

end GeneralizedSorting
