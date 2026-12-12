import GeneralizedSorting.CoinCost

/-! Exact weighted drift, including the zero-weight boundaries at 0 and N.
This is the arithmetic that makes the adjacent-swap chain contract.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

def boundaryWeight (N k : ℕ) : ℕ := (k + 1) * (N - (k + 1))

def chainMass (N : ℕ) : ℕ := ∑ k : Fin (N - 1), boundaryWeight N k.val

def quadraticWeight (N i : ℕ) : ℝ := (i : ℝ) * ((N : ℝ) - i)

theorem boundaryWeight_cast (N : ℕ) (k : Fin (N - 1)) :
    (boundaryWeight N k.val : ℝ) = quadraticWeight N (k.val + 1) := by
  unfold boundaryWeight quadraticWeight
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]

theorem weighted_boundary_indicator (N i : ℕ) (hi : i ≤ N) :
    (∑ k : Fin (N - 1), (boundaryWeight N k.val : ℝ) *
      (if k.val + 1 = i then 1 else 0)) = quadraticWeight N i := by
  by_cases hz : i = 0
  · subst i
    simp [quadraticWeight]
  by_cases he : i = N
  · subst i
    have hn : ∀ k : Fin (N - 1), k.val + 1 ≠ N := by intro k; omega
    simp [hn, quadraticWeight]
  let k : Fin (N - 1) := ⟨i - 1, by omega⟩
  have hk : k.val + 1 = i := by dsimp [k]; omega
  calc
    _ = (boundaryWeight N k.val : ℝ) := by
      rw [sum_eq_single k]
      · simp [hk]
      · intro b hb hbk
        have hn : b.val + 1 ≠ i := by
          intro heq
          apply hbk
          apply Fin.ext
          omega
        simp [hn]
      · simp
    _ = quadraticWeight N i := by rw [boundaryWeight_cast, hk]

theorem weighted_boundary_indicator_zero (N i : ℕ) (hi : i < N) :
    (∑ k : Fin (N - 1), (boundaryWeight N k.val : ℝ) *
      (if k.val = i then 1 else 0)) = quadraticWeight N (i + 1) := by
  simpa only [Nat.add_left_inj] using weighted_boundary_indicator N (i + 1) (by omega)

theorem weighted_boundary_drift {N : ℕ} (lo hi : Fin N) (hlt : lo < hi) :
    (∑ k : Fin (N - 1), (boundaryWeight N k.val : ℝ) *
      boundaryDrift lo.val hi.val k.val) = -2 * (hi.val - lo.val : ℕ) := by
  simp only [boundaryDrift, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [weighted_boundary_indicator N lo.val (Nat.le_of_lt lo.isLt),
    weighted_boundary_indicator_zero N hi.val hi.isLt,
    weighted_boundary_indicator_zero N lo.val lo.isLt,
    weighted_boundary_indicator N hi.val (Nat.le_of_lt hi.isLt)]
  unfold quadraticWeight
  rw [Nat.cast_sub (show lo.val ≤ hi.val from Nat.le_of_lt hlt)]
  push_cast
  ring

theorem extensionChoice_card_mass (N : ℕ) :
    Fintype.card (ExtensionChoice N) = 2 * chainMass N := by
  simp [ExtensionChoice, chainMass, boundaryWeight, Nat.mul_comm]

theorem chainMass_pos (N : ℕ) (hn : 2 ≤ N) : 0 < chainMass N := by
  let k : Fin (N - 1) := ⟨0, by omega⟩
  have hs : boundaryWeight N k.val ≤ chainMass N :=
    single_le_sum (fun b _ => Nat.zero_le (boundaryWeight N b.val)) (mem_univ k)
  have hp : 0 < boundaryWeight N k.val := by simp [boundaryWeight, k]; omega
  omega

theorem chainMass_le_cube (N : ℕ) : chainMass N ≤ N ^ 3 := by
  have h := extensionChoice_card_le N
  rw [extensionChoice_card_mass] at h
  omega

end GeneralizedSorting
