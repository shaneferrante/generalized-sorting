import GeneralizedSorting.WeightedDrift

/-! The concrete extension chain contracts in the weighted transposition
metric. All label multiplicities and both fair-coin outcomes are included.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

theorem finiteExpect_uniform {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    finiteExpect (PMF.uniformOfFintype α) f =
      (Fintype.card α : ℝ)⁻¹ * ∑ a, f a := by
  simp only [finiteExpect, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, mul_sum]

set_option maxHeartbeats 800000 in
theorem choice_distance_sum {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) (lo hi : Fin N) :
    (∑ c : ExtensionChoice N,
      (transpositionDistance Q (extensionStep Q c x)
        (extensionStep Q (transpositionCoinPerm lo hi c) y) : ℝ)) =
    ∑ k : Fin (N - 1), ∑ w : Fin ((k.val + 1) * (N - (k.val + 1))),
      twoCoinCost Q x y lo hi k w := by
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro w hw
  rw [Fintype.sum_bool]
  exact add_comm _ _

theorem choice_distance_sum_le {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) (lo hi : Fin N) (hlt : lo < hi)
    (hxy : y.val = x.val.trans (Equiv.swap lo hi)) :
    (∑ c : ExtensionChoice N,
      (transpositionDistance Q (extensionStep Q c x)
        (extensionStep Q (transpositionCoinPerm lo hi c) y) : ℝ)) ≤
      2 * (chainMass N : ℝ) * (hi.val - lo.val : ℕ) - 2 * (hi.val - lo.val : ℕ) := by
  rw [choice_distance_sum]
  calc
    _ ≤ ∑ k : Fin (N - 1), ∑ _w : Fin ((k.val + 1) * (N - (k.val + 1))),
        (2 * (hi.val - lo.val : ℕ) + boundaryDrift lo.val hi.val k.val) := by
      apply sum_le_sum
      intro k hk
      exact sum_le_sum (fun w _ => twoCoinCost_bound Q x y lo hi hlt hxy k w)
    _ = ∑ k : Fin (N - 1), (boundaryWeight N k.val : ℝ) *
        (2 * (hi.val - lo.val : ℕ) + boundaryDrift lo.val hi.val k.val) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, boundaryWeight]
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      rw [← sum_mul, weighted_boundary_drift lo hi hlt]
      have hm : (∑ k : Fin (N - 1), (boundaryWeight N k.val : ℝ)) = chainMass N := by
        simp [chainMass]
      rw [hm]
      ring

noncomputable def chainContraction (N : ℕ) : ℝ := 1 - (chainMass N : ℝ)⁻¹

theorem chainContraction_nonneg (N : ℕ) (hn : 2 ≤ N) : 0 ≤ chainContraction N := by
  have hm : (1 : ℝ) ≤ chainMass N := by exact_mod_cast chainMass_pos N hn
  have h := inv_le_one_of_one_le₀ hm
  unfold chainContraction
  linarith

theorem transposition_local_contraction {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (hn : 2 ≤ N)
    (x y : Extension Q) (lo hi : Fin N) (hlt : lo < hi)
    (hxy : y.val = x.val.trans (Equiv.swap lo hi)) :
    coupledDistance Q x y (transpositionCoinPerm lo hi) ≤
      chainContraction N * (hi.val - lo.val : ℕ) := by
  rw [coupledDistance, finiteExpect_uniform, extensionChoice_card_mass]
  have hm : (0 : ℝ) < chainMass N := by exact_mod_cast chainMass_pos N hn
  have hsum := choice_distance_sum_le Q x y lo hi hlt hxy
  calc
    _ ≤ ((2 * chainMass N : ℕ) : ℝ)⁻¹ *
        (2 * (chainMass N : ℝ) * (hi.val - lo.val : ℕ) - 2 * (hi.val - lo.val : ℕ)) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (by positivity))
    _ = _ := by
      unfold chainContraction
      push_cast
      field_simp

theorem extension_label_contraction {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (hn : 2 ≤ N) (x y : Extension Q) :
    ∃ e : Equiv.Perm (ExtensionChoice N), coupledDistance Q x y e ≤
      chainContraction N * (transpositionDistance Q x y : ℝ) :=
  path_label_coupling Q (chainContraction N) (transposition_local_contraction Q hn)
    (transpositionDistance_path Q x y)

end GeneralizedSorting
