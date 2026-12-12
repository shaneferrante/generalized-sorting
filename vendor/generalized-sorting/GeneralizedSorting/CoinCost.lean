import GeneralizedSorting.LocalCoupling

/-! The sum over the two equally likely coins, for each sampled boundary.
The four indicator terms include both inward terms when the link is adjacent.
-/

namespace GeneralizedSorting

noncomputable def twoCoinCost {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) (lo hi : Fin N) (k : Fin (N - 1))
    (w : Fin ((k.val + 1) * (N - (k.val + 1)))) : ℝ :=
  (transpositionDistance Q (extensionStep Q (⟨k, w⟩, false) x)
    (extensionStep Q (transpositionCoinPerm lo hi (⟨k, w⟩, false)) y) : ℝ) +
  (transpositionDistance Q (extensionStep Q (⟨k, w⟩, true) x)
    (extensionStep Q (transpositionCoinPerm lo hi (⟨k, w⟩, true)) y) : ℝ)

def boundaryDrift (lo hi k : ℕ) : ℝ :=
  (if k + 1 = lo then 1 else 0) + (if k = hi then 1 else 0) -
  (if k = lo then 1 else 0) - (if k + 1 = hi then 1 else 0)

theorem twoCoinCost_no_flip {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) (lo hi : Fin N) (k : Fin (N - 1))
    (w : Fin ((k.val + 1) * (N - (k.val + 1))))
    (hno : ¬ (hi.val = lo.val + 1 ∧ k.val = lo.val)) :
    twoCoinCost Q x y lo hi k w = (transpositionDistance Q x y : ℝ) +
      (transpositionDistance Q (adjacentMove Q k x) (adjacentMove Q k y) : ℝ) := by
  simp [twoCoinCost, transpositionCoinPerm, extensionCoinPerm, flipExtensionChoice, hno,
    extensionStep, Function.Involutive.toPerm]

theorem twoCoinCost_coalesces {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) (lo hi : Fin N)
    (hxy : y.val = x.val.trans (Equiv.swap lo hi)) (k : Fin (N - 1))
    (w : Fin ((k.val + 1) * (N - (k.val + 1))))
    (hshort : hi.val = lo.val + 1) (hpos : k.val = lo.val) :
    twoCoinCost Q x y lo hi k w = 0 := by
  have hp : (⟨k.val, by omega⟩ : Fin N) = lo := Fin.ext hpos
  have hq : (⟨k.val + 1, by omega⟩ : Fin N) = hi := by
    apply Fin.ext
    change k.val + 1 = hi.val
    omega
  have hstep : y.val = adjacentRankSwap k x.val := by
    simpa [adjacentRankSwap, hp, hq] using hxy
  have hx := adjacentMove_eq_of_valid_value Q x y k hstep
  have hy : adjacentMove Q k y = x := by
    rw [← hx]
    exact adjacentMove_involutive Q k x
  simp [twoCoinCost, transpositionCoinPerm, extensionCoinPerm, flipExtensionChoice,
    hshort, hpos, extensionStep, Function.Involutive.toPerm, hx, hy]

theorem twoCoinCost_bound {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) (lo hi : Fin N) (hlt : lo < hi)
    (hxy : y.val = x.val.trans (Equiv.swap lo hi)) (k : Fin (N - 1))
    (w : Fin ((k.val + 1) * (N - (k.val + 1)))) :
    twoCoinCost Q x y lo hi k w ≤
      2 * (hi.val - lo.val : ℕ) + boundaryDrift lo.val hi.val k.val := by
  have hold := transpositionDistance_le_swap lo hi hlt hxy
  by_cases hflip : hi.val = lo.val + 1 ∧ k.val = lo.val
  · rw [twoCoinCost_coalesces Q x y lo hi hxy k w hflip.1 hflip.2]
    have hw : hi.val - lo.val = 1 := by omega
    rw [hw]
    simp [boundaryDrift, hflip.1, hflip.2]
    norm_num
  rw [twoCoinCost_no_flip Q x y lo hi k w hflip]
  by_cases hleft : k.val = lo.val
  · have hgap : lo.val + 1 < hi.val := by omega
    have hnew := left_inward_distance_le Q x y lo hi hxy k hleft hgap
    have hsum : transpositionDistance Q x y +
        transpositionDistance Q (adjacentMove Q k x) (adjacentMove Q k y) + 1 ≤
          2 * (hi.val - lo.val) := by omega
    have hr : (transpositionDistance Q x y : ℝ) +
        (transpositionDistance Q (adjacentMove Q k x) (adjacentMove Q k y) : ℝ) + 1 ≤
          2 * (hi.val - lo.val : ℕ) := by exact_mod_cast hsum
    have hd : boundaryDrift lo.val hi.val k.val = -1 := by
      simp [boundaryDrift, hleft,
        show lo.val ≠ hi.val by omega, show lo.val + 1 ≠ hi.val by omega]
    rw [hd]
    linarith
  by_cases hright : k.val + 1 = hi.val
  · have hgap : lo.val + 1 < hi.val := by omega
    have hnew := right_inward_distance_le Q x y lo hi hxy k hright hgap
    have hsum : transpositionDistance Q x y +
        transpositionDistance Q (adjacentMove Q k x) (adjacentMove Q k y) + 1 ≤
          2 * (hi.val - lo.val) := by omega
    have hr : (transpositionDistance Q x y : ℝ) +
        (transpositionDistance Q (adjacentMove Q k x) (adjacentMove Q k y) : ℝ) + 1 ≤
          2 * (hi.val - lo.val : ℕ) := by exact_mod_cast hsum
    have hd : boundaryDrift lo.val hi.val k.val = -1 := by
      simp [boundaryDrift, hleft, hright, show hi.val ≠ lo.val by omega,
        show k.val ≠ hi.val by omega]
    rw [hd]
    linarith
  by_cases houtL : k.val + 1 = lo.val
  · have hnew := simultaneous_adjacent_distance_le Q x y lo hi hlt hxy k
    have hsum : transpositionDistance Q x y +
        transpositionDistance Q (adjacentMove Q k x) (adjacentMove Q k y) ≤
          2 * (hi.val - lo.val) + 1 := by omega
    have hd : boundaryDrift lo.val hi.val k.val = 1 := by
      simp only [boundaryDrift, if_pos houtL, if_neg hleft, if_neg hright,
        if_neg (show k.val ≠ hi.val by omega)]
      norm_num
    rw [hd]
    exact_mod_cast hsum
  by_cases houtR : k.val = hi.val
  · have hnew := simultaneous_adjacent_distance_le Q x y lo hi hlt hxy k
    have hsum : transpositionDistance Q x y +
        transpositionDistance Q (adjacentMove Q k x) (adjacentMove Q k y) ≤
          2 * (hi.val - lo.val) + 1 := by omega
    have hd : boundaryDrift lo.val hi.val k.val = 1 := by
      simp only [boundaryDrift, if_neg houtL, if_pos houtR, if_neg hleft, if_neg hright]
      norm_num
    rw [hd]
    exact_mod_cast hsum
  · have hnew := far_adjacent_distance_le Q x y lo hi hlt hxy k hleft houtR houtL hright
    have hsum : transpositionDistance Q x y +
        transpositionDistance Q (adjacentMove Q k x) (adjacentMove Q k y) ≤
          2 * (hi.val - lo.val) := by omega
    have hd : boundaryDrift lo.val hi.val k.val = 0 := by
      simp [boundaryDrift, hleft, hright, houtL, houtR]
    rw [hd, add_zero]
    exact_mod_cast hsum

end GeneralizedSorting
