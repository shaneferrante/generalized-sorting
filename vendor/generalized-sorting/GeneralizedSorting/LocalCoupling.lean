import GeneralizedSorting.LabelCoupling
import Mathlib.Data.Nat.Dist

/-! Local distance inequalities for the explicit extension-chain coupling.
No mixing estimate is assumed. Rejected proposals and valid swaps are both
handled by the actual adjacentMove definition.
-/

namespace GeneralizedSorting

theorem transpositionDistance_le_swap_dist {N : ℕ} {Q : Finset (Fin N × Fin N)}
    {x y : Extension Q} (a b : Fin N)
    (hxy : y.val = x.val.trans (Equiv.swap a b)) :
    transpositionDistance Q x y ≤ Nat.dist a.val b.val := by
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [Nat.dist_eq_sub_of_le hab.le]
    exact transpositionDistance_le_swap a b hab hxy
  · subst b
    have heq : y = x := Subtype.ext (by simpa using hxy)
    simp [heq]
  · rw [Nat.dist_eq_sub_of_le_right hab.le]
    exact transpositionDistance_le_swap b a hab (by simpa [Equiv.swap_comm b a] using hxy)

theorem rank_swap_after_both {N : ℕ} (x y : Equiv.Perm (Fin N)) (a b p q : Fin N)
    (hxy : y = x.trans (Equiv.swap a b)) :
    y.trans (Equiv.swap p q) = (x.trans (Equiv.swap p q)).trans
      (Equiv.swap ((Equiv.swap p q) a) ((Equiv.swap p q) b)) := by
  rw [hxy, ← Equiv.symm_trans_swap_trans a b (Equiv.swap p q)]
  apply Equiv.ext
  intro v
  simp

theorem adjacent_swap_width_le {N : ℕ} (lo hi p q : Fin N)
    (hlt : lo < hi) (hadj : q.val = p.val + 1) :
    Nat.dist ((Equiv.swap p q) lo).val ((Equiv.swap p q) hi).val ≤ hi.val - lo.val + 1 := by
  have hpq : p ≠ q := by intro h; subst q; omega
  by_cases hlp : lo = p <;> by_cases hlq : lo = q <;>
    by_cases hhp : hi = p <;> by_cases hhq : hi = q <;>
    simp_all [Equiv.swap_apply_def, Nat.dist] <;> omega

theorem adjacentMove_value_cases {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x : Extension Q) (k : Fin (N - 1)) :
    (adjacentMove Q k x).val = adjacentRankSwap k x.val ∨ adjacentMove Q k x = x := by
  by_cases hv : Compatible Q (adjacentRankSwap k x.val)
  · left
    simp [adjacentMove, restrictedMove, hv]
  · right
    simp [adjacentMove, restrictedMove, hv]

/-- Even when just one proposal succeeds, the distance grows by at most one.
This direct path argument avoids invoking the footrule metric identity. -/
theorem simultaneous_adjacent_distance_le {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) (lo hi : Fin N) (hlt : lo < hi)
    (hxy : y.val = x.val.trans (Equiv.swap lo hi)) (k : Fin (N - 1)) :
    transpositionDistance Q (adjacentMove Q k x) (adjacentMove Q k y) ≤ hi.val - lo.val + 1 := by
  have hold := transpositionDistance_le_swap lo hi hlt hxy
  rcases adjacentMove_value_cases Q x k with hx | hx <;>
    rcases adjacentMove_value_cases Q y k with hy | hy
  · have hnew : (adjacentMove Q k y).val = (adjacentMove Q k x).val.trans
        (Equiv.swap ((Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) lo)
          ((Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) hi)) := by
      rw [hx, hy]
      exact rank_swap_after_both _ _ _ _ _ _ hxy
    exact (transpositionDistance_le_swap_dist _ _ hnew).trans
      (adjacent_swap_width_le lo hi _ _ hlt rfl)
  · rw [hy]
    have htri := transpositionDistance_triangle Q (adjacentMove Q k x) x y
    have hx1 := transpositionDistance_adjacent_le Q x k
    rw [transpositionDistance_symm Q (adjacentMove Q k x) x] at htri
    omega
  · rw [hx]
    have htri := transpositionDistance_triangle Q x y (adjacentMove Q k y)
    have hy1 := transpositionDistance_adjacent_le Q y k
    omega
  · rw [hx, hy]
    omega

theorem adjacentMove_eq_of_valid_value {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) (k : Fin (N - 1))
    (hxy : y.val = adjacentRankSwap k x.val) : adjacentMove Q k x = y := by
  have hv : Compatible Q (adjacentRankSwap k x.val) := hxy ▸ y.property
  apply Subtype.ext
  simpa [adjacentMove, restrictedMove, hv] using hxy.symm

/-- Opposite coins coalesce when the link itself is the proposed adjacent swap. -/
theorem adjacent_link_coalesces {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) (k : Fin (N - 1))
    (hxy : y.val = adjacentRankSwap k x.val)
    (w : Fin ((k.val + 1) * (N - (k.val + 1)))) (b : Bool) :
    extensionStep Q (⟨k, w⟩, b) x = extensionStep Q (⟨k, w⟩, !b) y := by
  have hx := adjacentMove_eq_of_valid_value Q x y k hxy
  have hy : adjacentMove Q k y = x := by
    rw [← hx]
    exact adjacentMove_involutive Q k x
  cases b <;> simp [extensionStep, hx, hy]

theorem valid_moves_distance_bound {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) (lo hi : Fin N)
    (hxy : y.val = x.val.trans (Equiv.swap lo hi)) (k : Fin (N - 1))
    (hx : (adjacentMove Q k x).val = adjacentRankSwap k x.val)
    (hy : (adjacentMove Q k y).val = adjacentRankSwap k y.val) :
    transpositionDistance Q (adjacentMove Q k x) (adjacentMove Q k y) ≤
      Nat.dist ((Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) lo).val
        ((Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) hi).val := by
  apply transpositionDistance_le_swap_dist
  rw [hx, hy]
  exact rank_swap_after_both _ _ _ _ _ _ hxy

theorem inverse_rank_fixed {N : ℕ} (x y : Equiv.Perm (Fin N)) (lo hi p : Fin N)
    (hxy : y = x.trans (Equiv.swap lo hi)) (hpl : p ≠ lo) (hph : p ≠ hi) :
    y.symm p = x.symm p := by
  rw [hxy]
  simp [Equiv.swap_apply_of_ne_of_ne hpl hph]

theorem far_adjacent_distance_le {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) (lo hi : Fin N) (hlt : lo < hi)
    (hxy : y.val = x.val.trans (Equiv.swap lo hi)) (k : Fin (N - 1))
    (hpl : k.val ≠ lo.val) (hph : k.val ≠ hi.val)
    (hql : k.val + 1 ≠ lo.val) (hqh : k.val + 1 ≠ hi.val) :
    transpositionDistance Q (adjacentMove Q k x) (adjacentMove Q k y) ≤ hi.val - lo.val := by
  let p : Fin N := ⟨k.val, by omega⟩
  let q : Fin N := ⟨k.val + 1, by omega⟩
  have hp1 : p ≠ lo := fun h => hpl (congrArg Fin.val h)
  have hp2 : p ≠ hi := fun h => hph (congrArg Fin.val h)
  have hq1 : q ≠ lo := fun h => hql (congrArg Fin.val h)
  have hq2 : q ≠ hi := fun h => hqh (congrArg Fin.val h)
  have hvalid : Compatible Q (adjacentRankSwap k x.val) ↔
      Compatible Q (adjacentRankSwap k y.val) := by
    rw [compatible_adjacent_swap_iff Q x.val x.property k,
      compatible_adjacent_swap_iff Q y.val y.property k]
    change ((x.val.symm p, x.val.symm q) ∉ Q) ↔ ((y.val.symm p, y.val.symm q) ∉ Q)
    rw [inverse_rank_fixed _ _ lo hi p hxy hp1 hp2, inverse_rank_fixed _ _ lo hi q hxy hq1 hq2]
  by_cases hxv : Compatible Q (adjacentRankSwap k x.val)
  · have hyv := hvalid.mp hxv
    have hx : (adjacentMove Q k x).val = adjacentRankSwap k x.val := by
      simp [adjacentMove, restrictedMove, hxv]
    have hy : (adjacentMove Q k y).val = adjacentRankSwap k y.val := by
      simp [adjacentMove, restrictedMove, hyv]
    have hb := valid_moves_distance_bound Q x y lo hi hxy k hx hy
    change transpositionDistance Q _ _ ≤ Nat.dist ((Equiv.swap p q) lo).val
      ((Equiv.swap p q) hi).val at hb
    simpa [Equiv.swap_apply_of_ne_of_ne hp1.symm hq1.symm,
      Equiv.swap_apply_of_ne_of_ne hp2.symm hq2.symm, Nat.dist_eq_sub_of_le hlt.le] using hb
  · have hyv : ¬ Compatible Q (adjacentRankSwap k y.val) := fun h => hxv (hvalid.mpr h)
    simpa [adjacentMove, restrictedMove, hxv, hyv] using transpositionDistance_le_swap lo hi hlt hxy

theorem left_inward_distance_le {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) (lo hi : Fin N)
    (hxy : y.val = x.val.trans (Equiv.swap lo hi)) (k : Fin (N - 1))
    (hpos : k.val = lo.val) (hgap : lo.val + 1 < hi.val) :
    transpositionDistance Q (adjacentMove Q k x) (adjacentMove Q k y) ≤ hi.val - lo.val - 1 := by
  let mid : Fin N := ⟨k.val + 1, by omega⟩
  have hlm : lo < mid := by change lo.val < k.val + 1; omega
  have hmh : mid < hi := by change k.val + 1 < hi.val; omega
  have hp : (⟨k.val, by omega⟩ : Fin N) = lo := Fin.ext hpos
  have hback := rank_swap_reverse x.val y.val lo hi hxy
  have hxnot := (long_swap_forbids_interior_arcs Q x.val lo mid hi hlm hmh
    (hxy ▸ y.property)).1
  have hynot := (long_swap_forbids_interior_arcs Q y.val lo mid hi hlm hmh
    (hback ▸ x.property)).1
  have hx := adjacentMove_val_of_allowed Q x k (by simpa only [hp] using hxnot)
  have hy := adjacentMove_val_of_allowed Q y k (by simpa only [hp] using hynot)
  have hb := valid_moves_distance_bound Q x y lo hi hxy k hx hy
  change transpositionDistance Q _ _ ≤ Nat.dist ((Equiv.swap _ mid) lo).val
    ((Equiv.swap _ mid) hi).val at hb
  rw [hp, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (ne_of_gt (hlm.trans hmh)) (ne_of_gt hmh),
    Nat.dist_eq_sub_of_le hmh.le] at hb
  dsimp [mid] at hb
  omega

theorem right_inward_distance_le {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) (lo hi : Fin N)
    (hxy : y.val = x.val.trans (Equiv.swap lo hi)) (k : Fin (N - 1))
    (hpos : k.val + 1 = hi.val) (hgap : lo.val + 1 < hi.val) :
    transpositionDistance Q (adjacentMove Q k x) (adjacentMove Q k y) ≤ hi.val - lo.val - 1 := by
  let mid : Fin N := ⟨k.val, by omega⟩
  have hlm : lo < mid := by change lo.val < k.val; omega
  have hmh : mid < hi := by change k.val < hi.val; omega
  have hq : (⟨k.val + 1, by omega⟩ : Fin N) = hi := Fin.ext hpos
  have hback := rank_swap_reverse x.val y.val lo hi hxy
  have hxnot := (long_swap_forbids_interior_arcs Q x.val lo mid hi hlm hmh
    (hxy ▸ y.property)).2
  have hynot := (long_swap_forbids_interior_arcs Q y.val lo mid hi hlm hmh
    (hback ▸ x.property)).2
  have hx := adjacentMove_val_of_allowed Q x k (by simpa only [hq] using hxnot)
  have hy := adjacentMove_val_of_allowed Q y k (by simpa only [hq] using hynot)
  have hb := valid_moves_distance_bound Q x y lo hi hxy k hx hy
  change transpositionDistance Q _ _ ≤ Nat.dist ((Equiv.swap mid _) lo).val
    ((Equiv.swap mid _) hi).val at hb
  rw [hq, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (ne_of_lt hlm) (ne_of_lt (hlm.trans hmh)),
    Nat.dist_eq_sub_of_le hlm.le] at hb
  dsimp [mid] at hb
  omega

end GeneralizedSorting
