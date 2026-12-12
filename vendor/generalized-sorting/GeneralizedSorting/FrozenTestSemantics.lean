import GeneralizedSorting.QueryFrozenTest
import GeneralizedSorting.QueryTapeLaw

namespace GeneralizedSorting.QueryRAM

/-- Fixed-oracle probability specification, not an implementation primitive. -/
def frozenSpec {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : PairPrediction N) (oracle : Query G → Bool) (Q : Finset (Fin N × Fin N))
    (R confidence : ℕ) (fallback : Fin m) : BitProgram (TestOutput N m) :=
  (RandomRAM.testListProgram m R confidence fallback).map
    (fun samples => scanOutcome edgeAt (fun i => prediction (edgeAt i).tail (edgeAt i).head) oracle samples Q)

theorem frozenSpec_run {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : PairPrediction N) (oracle : Query G → Bool) (Q : Finset (Fin N × Fin N))
    (R confidence : ℕ) (fallback : Fin m) (tape : ℕ → Fin 2) (offset : ℕ) :
    (frozenSpec edgeAt prediction oracle Q R confidence fallback).run tape offset =
      (scanOutcome edgeAt (fun i => prediction (edgeAt i).tail (edgeAt i).head) oracle
        ((RandomRAM.testListProgram m R confidence fallback).run tape offset).1 Q,
        offset + Machine.testSampleBits m R confidence) := by
  simp only [frozenSpec, BitProgram.run_map, RandomRAM.testListProgram_run]

theorem frozenSpec_law {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : PairPrediction N) (oracle : Query G → Bool) (Q : Finset (Fin N × Fin N))
    (R confidence : ℕ) (fallback : Fin m) :
    (frozenSpec edgeAt prediction oracle Q R confidence fallback).law =
      (frozenTestProgram edgeAt (fun i => prediction (edgeAt i).tail (edgeAt i).head) Q R confidence fallback).law oracle := by
  rw [frozenSpec, BitProgram.law_map, RandomRAM.testListProgram_law, PMF.map_comp,
    frozenTestProgram, QueryProgram.law_bind, QueryProgram.fromBits_law]
  simp_rw [scanTest_law]
  rfl

theorem frozenSpec_bits {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : PairPrediction N) (oracle : Query G → Bool) (Q : Finset (Fin N × Fin N))
    (R confidence : ℕ) (fallback : Fin m) :
    (frozenSpec edgeAt prediction oracle Q R confidence fallback).bitCount ≤ Machine.testSampleBits m R confidence :=
  ((RandomRAM.testListProgram m R confidence fallback).map_bits_le _).trans
    (RandomRAM.testListProgram_bits m R confidence fallback)

theorem frozenSpec_miss {N m : ℕ} {G : Input N} [NeZero m] (edgeAt : Fin m → Query G)
    (prediction : PairPrediction N) (oracle : Query G → Bool) (Q : Finset (Fin N × Fin N))
    (R confidence : ℕ) (fallback : Fin m) (hR : 0 < R) (hc : 0 < confidence)
    (hdensity : 2 ≤ (R : ℝ) * eventProbability (PMF.uniformOfFintype (Fin m))
      (inversionIndices edgeAt (fun i => prediction (edgeAt i).tail (edgeAt i).head) oracle)) :
    eventProbability (frozenSpec edgeAt prediction oracle Q R confidence fallback).law
      (cleanTestEvent N m) ≤ (confidence : ℝ)⁻¹ := by
  rw [frozenSpec_law]
  exact frozenTestProgram_miss edgeAt _ oracle Q R confidence fallback hR hc hdensity

end GeneralizedSorting.QueryRAM
