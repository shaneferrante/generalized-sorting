import GeneralizedSorting.ExtensionPotential

/-! Total zero-query prediction program, including the empty/singleton cases.
Its probability guarantee refers to the actual bounded-bit program law.
-/

namespace GeneralizedSorting

def zeroQueryPredictionProgram {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (confidence : ℕ) : BitProgram (PairPrediction N) :=
  if hn : 2 ≤ N then balancedPredictionProgram Q hn confidence
    else .ret (fun u v => decide (u < v))

theorem small_prediction_balanced {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (hn : N ≤ 1) (prediction : PairPrediction N) :
    BalancedPrediction Q prediction := by
  intro u v hne
  have heq : u = v := by apply Fin.ext; omega
  exact (hne heq).elim

theorem zeroQueryPredictionProgram_failure {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (confidence : ℕ) (hc : 0 < confidence) :
    eventProbability (zeroQueryPredictionProgram Q confidence).law (predictionFailure Q) ≤
      (confidence : ℝ)⁻¹ := by
  classical
  by_cases hn : 2 ≤ N
  · simpa [zeroQueryPredictionProgram, hn] using balancedPredictionProgram_failure Q hn confidence hc
  · have hsmall : N ≤ 1 := by omega
    have hg := small_prediction_balanced Q hsmall (fun u v => decide (u < v))
    simp [zeroQueryPredictionProgram, hn, BitProgram.law, eventProbability,
      finiteExpect_pure, predictionFailure, hg]

theorem zeroQueryPredictionProgram_bits {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (confidence : ℕ) :
    (zeroQueryPredictionProgram Q confidence).bitCount ≤ 1048576 * confidence * N ^ 15 := by
  by_cases hn : 2 ≤ N
  · simpa [zeroQueryPredictionProgram, hn] using balancedPredictionProgram_bits Q hn confidence
  · simp [zeroQueryPredictionProgram, hn, BitProgram.bitCount]

end GeneralizedSorting
