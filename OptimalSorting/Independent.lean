import OptimalSorting.DoubleSample
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Independent finite tapes, one per column. These sums include the tapes of
columns whose bits a lazy execution never inspects. -/
namespace OptimalSorting.Independent
open Finset SampleCount Real

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

theorem average_product (f : ι → Ω → ℝ) :
    average (fun w : ι → Ω => ∏ j, f j (w j)) = ∏ j, average (f j) := by
  classical
  unfold average
  rw [prod_div_distrib,Fintype.prod_sum,Fintype.card_fun,Nat.cast_pow]
  simp

theorem average_product_on [Nonempty Ω] (C : Finset ι) (f : ι → Ω → ℝ) :
    average (fun w : ι → Ω => ∏ j ∈ C, f j (w j)) = ∏ j ∈ C, average (f j) := by
  classical
  have hh := average_product (fun j t => if j ∈ C then f j t else 1)
  have he (j : ι) : average (fun t : Ω => if j ∈ C then f j t else 1) =
      if j ∈ C then average (f j) else 1 := by by_cases h : j ∈ C <;> simp [h,average_const]
  simpa only [Fintype.prod_ite_mem,he] using hh

theorem marginal [Nonempty Ω] (i : ι) (f : Ω → ℝ) :
    average (fun w : ι → Ω => f (w i)) = average f := by
  classical
  simpa using average_product_on ({i} : Finset ι) (fun _ => f)

def extend {α β : Type*} [DecidableEq α] (C : Finset α) (w : C → β) (d : β) (y : α) :=
  if hy : y ∈ C then w ⟨y,hy⟩ else d

theorem union_bound {α : Type*} (A : Finset α) (event : α → Ω → Prop) [∀ j, DecidablePred (event j)] :
    average (fun w : Ω => if ∃ j ∈ A, event j w then (1:ℝ) else 0) ≤
      ∑ j ∈ A, average (fun w => if event j w then (1:ℝ) else 0) := by
  rw [← average_sum]
  apply average_mono
  intro w
  split
  next h =>
    obtain ⟨j,hj,he⟩ := h
    exact (show (1:ℝ) ≤ if event j w then 1 else 0 by simp [he]).trans
      (single_le_sum (f := fun j => if event j w then (1:ℝ) else 0)
        (fun j _ => by by_cases hv : event j w <;> simp [hv]) hj)
  next => exact sum_nonneg (fun j _ => by by_cases hv : event j w <;> simp [hv])

/-- Independent survivor bits may have different probabilities. The exponential
moment controls all survivors in a row even when their marginal bounds differ. -/
theorem survivor_tail [Nonempty Ω] (C : Finset ι) (survives : ι → Ω → Bool)
    (ε b : ℝ)
    (hm : ∀ j ∈ C, average (fun t => if survives j t then (1:ℝ) else 0) ≤ ε) :
    average (fun w : ι → Ω => if b ≤ ((C.filter fun j => survives j (w j)).card:ℝ) then (1:ℝ) else 0) ≤
      exp ((C.card:ℝ)*ε - log 2*b) := by
  classical
  let f := fun j t => 1+(if survives j t then (1:ℝ) else 0)
  have hf (j : ι) : 0 ≤ average (f j) := by
    unfold average; exact div_nonneg (sum_nonneg fun _ _ => by dsimp [f]; split <;> norm_num) (by positivity)
  have hprod := average_product_on C f
  have point (w : ι → Ω) : ∏ j ∈ C, f j (w j) = (2:ℝ)^(C.filter (fun j => survives j (w j))).card := by
    have e (j : ι) : f j (w j) = if survives j (w j) then (2:ℝ) else 1 := by
      dsimp [f]; split <;> norm_num
    simp only [e,← prod_filter,prod_const]
  have hmom : average (fun w : ι → Ω => ∏ j ∈ C, f j (w j)) ≤ exp ((C.card:ℝ)*ε) := calc
    _ = ∏ j ∈ C, average (f j) := hprod
    _ ≤ ∏ _j ∈ C, exp ε := by
      apply prod_le_prod (fun j _ => hf j)
      intro j hj
      unfold f; rw [average_add, average_const]
      linarith [Real.add_one_le_exp ε,hm j hj]
    _ = exp ((C.card:ℝ)*ε) := by rw [prod_const,Real.exp_nat_mul]
  have bound (w : ι → Ω) :
      (if b ≤ ((C.filter fun j => survives j (w j)).card:ℝ) then (1:ℝ) else 0) ≤
        exp (-(log 2*b))*(∏ j ∈ C, f j (w j)) := by
    rw [point,show (2:ℝ)^(C.filter fun j => survives j (w j)).card =
      exp ((C.filter fun j => survives j (w j)).card * log 2) by rw [exp_nat_mul,exp_log (by norm_num)],← exp_add]
    split
    next ht => exact Real.one_le_exp_iff.mpr (by nlinarith [mul_le_mul_of_nonneg_right ht (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))])
    next => positivity
  have hh := average_mono _ _ bound
  rw [average_mul] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring))

end OptimalSorting.Independent
