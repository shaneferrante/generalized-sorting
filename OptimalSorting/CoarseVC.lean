import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

namespace OptimalSorting.Coarse
open Finset

/-- Positions may name repeated edges. Orient each input pair in the direction for which
a prediction counts as an error. Then its membership bit is a strict rank comparison. -/
def patterns {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (u v : ι → Fin n) :
    Finset (Finset ι) :=
  univ.image fun π : Equiv.Perm (Fin n) => univ.filter fun i => π (u i) < π (v i)

def incidence {n : ℕ} (u v : Fin (n+1)) (j : Fin n) : ℝ :=
  (if v = j.succ then 1 else 0) - (if u = j.succ then 1 else 0)

private theorem sum_at {n : ℕ} (p : Fin (n+1) → ℝ) (u : Fin (n+1)) :
    (∑ j : Fin n, (if u = j.succ then (1:ℝ) else 0)*(p j.succ-p 0)) = p u-p 0 := by
  refine Fin.cases ?_ (fun k => ?_) u
  · simp [Ne.symm (Fin.succ_ne_zero _)]
  · simp [ite_mul]

theorem eval_incidence {n : ℕ} (p : Fin (n+1) → ℝ) (u v : Fin (n+1)) :
    (∑ j : Fin n, incidence u v j * (p j.succ-p 0)) = p v-p u := by
  simp only [incidence, sub_mul, Finset.sum_sub_distrib, sum_at]; ring

/-- The grounded incidence vectors of any shattered set are independent. This is the
linear-algebra form of the forest argument and gives the n-1 bound with repeated draws. -/
theorem shattered_card {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (u v : ι → Fin (n+1)) (hne : ∀ i, u i ≠ v i)
    (s : Finset ι) (hs : (patterns u v).Shatters s) : s.card ≤ n := by
  classical
  let e := fun i : s => incidence (u i.val) (v i.val)
  have hli : LinearIndependent ℝ e := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    let positive := s.filter fun i => ∃ h : i ∈ s, 0 < c ⟨i,h⟩
    obtain ⟨W, hw, he⟩ := hs (Finset.filter_subset _ _ : positive ⊆ s)
    obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hw
    let p := fun j : Fin (n+1) => ((π j).val : ℝ)
    have hsign (i : s) : 0 < c i ↔ p (u i.val) < p (v i.val) := by
      have hh := Finset.ext_iff.mp he i.val
      simp [i.property] at hh
      exact hh.symm.trans (by simp [p])
    have hdiff (i : s) : p (v i.val) - p (u i.val) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro eq
      have heq : (π (v i.val)).val = (π (u i.val)).val := by dsimp [p] at eq; exact_mod_cast eq
      exact hne _ (π.injective (Fin.ext heq)).symm
    have hnonneg (i : s) : 0 ≤ c i * (p (v i.val)-p (u i.val)) := by
      by_cases hh : 0 < c i
      · exact mul_nonneg hh.le (sub_nonneg.mpr ((hsign i).mp hh).le)
      · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hh)
          (sub_nonpos.mpr (le_of_not_gt (fun h => hh ((hsign i).mpr h))))
    have hzero (j : Fin n) : (∑ i : s, c i * e i j) = 0 := by
      simpa [Finset.sum_apply] using congrFun hc j
    have hz : ∑ i : s, c i*(p (v i.val)-p (u i.val)) = 0 := calc
      _ = ∑ i : s, ∑ j : Fin n, (c i*e i j)*(p j.succ-p 0) := by
        apply Finset.sum_congr rfl; intro i _
        rw [← eval_incidence p (u i.val) (v i.val), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; dsimp [e]; ring
      _ = ∑ j : Fin n, (∑ i : s, c i*e i j)*(p j.succ-p 0) := by
        rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ = 0 := by simp only [hzero, zero_mul, Finset.sum_const_zero]
    intro i
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hz i
      (Finset.mem_univ _))).resolve_right (hdiff i)
  simpa using hli.fintype_card_le_finrank

theorem vc_dimension {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (u v : ι → Fin (n+1)) (hne : ∀ i, u i ≠ v i) :
    (patterns u v).vcDim ≤ n :=
  Finset.sup_le fun s hs => shattered_card u v hne s (Finset.mem_shatterer.mp hs)

theorem trace_count {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (u v : ι → Fin (n+1)) (hne : ∀ i, u i ≠ v i) :
    (patterns u v).card ≤ ∑ k ∈ Finset.Iic n, (Fintype.card ι).choose k := by
  exact (Finset.card_le_card_shatterer _).trans (Finset.card_shatterer_le_sum_vcDim.trans
    (Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr (vc_dimension u v hne))))

end OptimalSorting.Coarse
