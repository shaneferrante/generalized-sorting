import GeneralizedSorting.LocalGuarantee

/-! Explicit logarithmic query bound for inverse-polynomial learner failure.
Only natural arithmetic is executed. This is a query bound and a polynomial
random-bit bound, not a claim of polynomial machine time.
-/

namespace GeneralizedSorting

theorem localRounds_le {N : ℕ} (hn : 0 < N) :
    N + localMistakeCap N + 1 ≤ 5 * (N + 1) * Nat.clog 2 (N + 1) := by
  have hk : 0 < Nat.clog 2 (N + 1) := Nat.clog_pos (by decide) (by omega)
  have hm := Nat.mul_le_mul_left (N + 1) (show 1 ≤ Nat.clog 2 (N + 1) by omega)
  unfold localMistakeCap
  nlinarith

theorem localConfidence_pow_le {N : ℕ} (hn : 0 < N) (C : ℕ) :
    localConfidence N ((N + 1) ^ C) ≤ (N + 1) ^ (C + 6) := by
  have hk : Nat.clog 2 (N + 1) ≤ N + 1 := rejectionBits_le (N + 1)
  have ht := (localRounds_le hn).trans (Nat.mul_le_mul_left (5 * (N + 1)) hk)
  have h4 : 10 ≤ (N + 1) ^ 4 := by
    have hp := Nat.pow_le_pow_left (show 2 ≤ N + 1 by omega) 4
    norm_num at hp
    omega
  have hm := Nat.mul_le_mul_right ((N + 1) ^ 2) h4
  have hbase : 2 * (N + localMistakeCap N + 1) ≤ (N + 1) ^ 6 := by
    nlinarith [show (N + 1) ^ 4 * (N + 1) ^ 2 = (N + 1) ^ 6 by ring]
  unfold localConfidence
  apply (Nat.mul_le_mul_right ((N + 1) ^ C) hbase).trans_eq
  rw [← pow_add, Nat.add_comm 6 C]

theorem localConfidence_clog_le {N : ℕ} (hn : 0 < N) (C : ℕ) :
    Nat.clog 2 (localConfidence N ((N + 1) ^ C)) ≤ (C + 6) * Nat.clog 2 (N + 1) := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  apply (localConfidence_pow_le hn C).trans
  have hp := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (N + 1)) (C + 6)
  simpa [← pow_mul, Nat.mul_comm] using hp

theorem localPredictProgram_polynomial_accuracy {N m : ℕ} {G : Input N}
    (edgeAt : Fin m → Query G) (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G)
    (r C : ℕ) (hr : 0 < r) (Q : Finset (Fin N × Fin N)) (hQ : Compatible Q h.rank) :
    eventProbability ((localPredictProgram edgeAt rows r ((N + 1) ^ C) Q).law (fun q => q.answer h))
      (localFailureEvent edgeAt rows h r) ≤ ((N + 1 : ℝ) ^ C)⁻¹ := by
  have hp : 0 < (N + 1) ^ C := by positivity
  simpa only [Nat.cast_pow, Nat.cast_add_one] using
    localPredictProgram_failure edgeAt rows h r ((N + 1) ^ C) hr hp Q hQ

theorem localPredictProgram_logarithmic_queries {N m : ℕ} {G : Input N}
    (edgeAt : Fin m → Query G) (rows : Fin N → Finset (Fin m)) (r C : ℕ)
    (hn : 0 < N) (hr : 0 < r) (Q : Finset (Fin N × Fin N)) :
    (localPredictProgram edgeAt rows r ((N + 1) ^ C) Q).queryCount ≤
      60 * (C + 6) * N * r * (Nat.clog 2 (N + 1)) ^ 2 := by
  apply (localPredictProgram_queries edgeAt rows r _ hr Q).trans
  have ht := localRounds_le hn
  have hc := localConfidence_clog_le hn C
  have hm := Nat.mul_le_mul ht (Nat.mul_le_mul_left (6 * r) hc)
  have hN := Nat.mul_le_mul_right (30 * (C + 6) * r * (Nat.clog 2 (N + 1)) ^ 2)
    (show N + 1 ≤ 2 * N by omega)
  nlinarith

end GeneralizedSorting
