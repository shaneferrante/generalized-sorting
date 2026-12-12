import GeneralizedSorting.AssemblePrediction

namespace GeneralizedSorting

theorem square_le_four_two_pow (k : ℕ) : (k + 1) ^ 2 ≤ 4 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 2
    · interval_cases k <;> norm_num
    · rw [pow_succ (2 : ℕ) k]
      nlinarith

theorem clog_square_le_four_vertices {N : ℕ} (hn : 0 < N) :
    Nat.clog 2 (N + 1) ^ 2 ≤ 4 * N := by
  have hL := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < N + 1)
  have hpow := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < N + 1)
  simp only [Nat.pred_eq_sub_one] at hpow
  have hs := square_le_four_two_pow (Nat.clog 2 (N + 1) - 1)
  have he : Nat.clog 2 (N + 1) - 1 + 1 = Nat.clog 2 (N + 1) := by omega
  rw [he] at hs
  omega

theorem vertices_succ_le_two_pow (N : ℕ) : N + 1 ≤ 2 ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih => rw [pow_succ]; omega

theorem clog_le_vertices (N : ℕ) : Nat.clog 2 (N + 1) ≤ N :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (vertices_succ_le_two_pow N)

end GeneralizedSorting
