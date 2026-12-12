import GeneralizedSorting.BucketDegree
import GeneralizedSorting.PublicEdges

/-! Exact endpoint-incidence accounting for the concrete degree partition.
These sums control repeated expansion phases and errors on retained cores.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

theorem endpoint_weight_sum {N : ℕ} (P : Finset (Fin N × Fin N)) (w : Fin N → ℝ) :
    (∑ e ∈ P, (w e.1 + w e.2)) = ∑ v : Fin N, (arcDegree P v : ℝ) * w v := by
  have ho : (∑ e ∈ P, w e.1) = ∑ v : Fin N, ((P.filter (fun e => e.1 = v)).card : ℝ) * w v := by
    simpa using (sum_fiberwise' P Prod.fst w).symm
  have hi : (∑ e ∈ P, w e.2) = ∑ v : Fin N, ((P.filter (fun e => e.2 = v)).card : ℝ) * w v := by
    simpa using (sum_fiberwise' P Prod.snd w).symm
  rw [sum_add_distrib, ho, hi, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  simp [arcDegree, add_mul]

theorem degreeBucket_weight_sum {N : ℕ} (P : Finset (Fin N × Fin N)) (w : ℕ → ℕ → ℝ) :
    (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N, ((edgeBucket P i j).card : ℝ) * w i j) =
      ∑ e ∈ P, w (Nat.clog 2 (arcDegree P e.1)) (Nat.clog 2 (arcDegree P e.2)) := by
  let s := degreeIndices N ×ˢ degreeIndices N
  have hu : s.biUnion (fun ij => edgeBucket P ij.1 ij.2) = P := by
    ext e
    simp only [s, mem_biUnion, mem_product, Prod.exists]
    constructor
    · rintro ⟨i, j, _, he⟩; exact (mem_filter.mp he).1
    · intro he
      exact ⟨_, _, ⟨degree_class_in_indices P e.1, degree_class_in_indices P e.2⟩, mem_own_edgeBucket he⟩
  rw [← sum_product (f := fun ij : ℕ × ℕ => ((edgeBucket P ij.1 ij.2).card : ℝ) * w ij.1 ij.2)]
  calc
    _ = ∑ ij ∈ s, ∑ e ∈ edgeBucket P ij.1 ij.2,
        w (Nat.clog 2 (arcDegree P e.1)) (Nat.clog 2 (arcDegree P e.2)) := by
      apply sum_congr rfl
      intro ij hij
      rw [show ((edgeBucket P ij.1 ij.2).card : ℝ) * w ij.1 ij.2 =
        ∑ _e ∈ edgeBucket P ij.1 ij.2, w ij.1 ij.2 by simp]
      apply sum_congr rfl
      intro e he
      have hd := edgeBucket_support P ij.1 ij.2 he
      rw [(mem_degreeBucket.mp hd.1).2, (mem_degreeBucket.mp hd.2).2]
    _ = _ := by rw [← sum_biUnion (edgeBucket_pairwise_disjoint P s), hu]

theorem degreeBucket_inverse_sum {N : ℕ} (P : Finset (Fin N × Fin N)) :
    (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N,
      (((edgeBucket P i j).card : ℝ) * ((2 : ℝ) ^ i)⁻¹ +
      ((edgeBucket P i j).card : ℝ) * ((2 : ℝ) ^ j)⁻¹)) ≤ N := by
  simp_rw [← mul_add]
  rw [degreeBucket_weight_sum, endpoint_weight_sum P (fun v => ((2 : ℝ) ^ Nat.clog 2 (arcDegree P v))⁻¹)]
  have hle : (∑ v : Fin N, (arcDegree P v : ℝ) * ((2 : ℝ) ^ Nat.clog 2 (arcDegree P v))⁻¹) ≤
      ∑ _v : Fin N, (1 : ℝ) := by
    apply sum_le_sum
    intro v _
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (arcDegree P v)
  simpa using hle

theorem degreeBucket_errors_sum {N : ℕ} (P : Finset (Fin N × Fin N)) (errors : ℕ → ℕ → ℕ)
    (herror : ∀ i ∈ degreeIndices N, ∀ j ∈ degreeIndices N,
      (2 ^ i + 2 ^ j) * errors i j ≤ (edgeBucket P i j).card) :
    (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N, (errors i j : ℝ)) ≤ N := by
  apply (sum_le_sum (fun i hi => sum_le_sum (fun j hj => ?_))).trans (degreeBucket_inverse_sum P)
  have he : ((2 : ℝ) ^ i + (2 : ℝ) ^ j) * errors i j ≤ (edgeBucket P i j).card := by
    exact_mod_cast herror i hi j hj
  have hprod : (2 : ℝ) ^ i * errors i j ≤ (edgeBucket P i j).card := by
    have hpos : 0 ≤ (2 : ℝ) ^ j * errors i j := by positivity
    nlinarith
  have he1 : (errors i j : ℝ) ≤ ((edgeBucket P i j).card : ℝ) / (2 : ℝ) ^ i := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have hz : (0 : ℝ) ≤ ((edgeBucket P i j).card : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by positivity
  simpa [div_eq_mul_inv] using he1.trans (le_add_of_nonneg_right hz)

end GeneralizedSorting
