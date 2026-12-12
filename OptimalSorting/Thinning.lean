import OptimalSorting.ConditionalRisk
import Mathlib.Data.Fin.Tuple.Basic

namespace OptimalSorting.SampleCount
open Finset

/-- Boolean thinning of N independent draws; this is the expectation operator of
the binomial count, evaluated recursively to avoid factorials at p=0 or p=1. -/
noncomputable def bin (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => (1-p)*bin p n f + p*bin p n (fun j => f (j+1))

theorem bin_mono (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ)
    (f g : ℕ → ℝ) (h : ∀ j, f j ≤ g j) : bin p n f ≤ bin p n g := by
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih =>
    simp only [bin]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ h) (by linarith))
      (mul_le_mul_of_nonneg_left (ih _ _ (fun j => h (j+1))) hp)

theorem bin_const (p c : ℝ) (n : ℕ) : bin p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bin, ih]; ring

theorem bin_add (p : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    bin p n (fun j => f j + g j) = bin p n f + bin p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [bin, ih]
    ring

theorem bin_mul (p c : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    bin p n (fun j => c*f j) = c * bin p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [bin, ih]
    ring

/-- The second moment around any center; the variance term is np(1-p). -/
theorem bin_square (p : ℝ) (n : ℕ) (a : ℝ) :
    bin p n (fun j => ((j:ℝ)-a)^2) = n*p*(1-p) + ((n:ℝ)*p-a)^2 := by
  induction n generalizing a with
  | zero => simp [bin]
  | succ n ih =>
    simp only [bin, ih]
    have he : (fun j : ℕ => (((j+1:ℕ):ℝ)-a)^2) = fun j : ℕ => ((j:ℝ)-(a-1))^2 := by
      funext j; push_cast; ring
    rw [he, ih]; push_cast; ring

theorem average_cons {α : Type*} [Fintype α] (n : ℕ) (f : Tape (n+1) α → ℝ) :
    average f = average (fun a : α => average (fun w : Tape n α => f (Fin.cons a w))) := by
  classical
  unfold average
  have he := (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp f
  rw [← he, Fintype.sum_prod_type]
  change (∑ a, ∑ w, f (Fin.cons a w)) / _ = _
  simp only [Tape, Fintype.card_fun, Fintype.card_fin, pow_succ,
    Nat.cast_mul, Nat.cast_pow, ← Finset.sum_div]
  ring

theorem observed_cons (E : Finset ℕ) (n : ℕ) (a : E) (w : Tape n E) :
    observed E (Fin.cons a w) = insert a.val (observed E w) := by
  ext i
  simp only [observed, Finset.mem_image, Finset.mem_insert, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j,h⟩
    refine Fin.cases (fun hh => Or.inl hh.symm) (fun j hh => Or.inr ⟨j, hh⟩) j h
  · rintro (rfl | ⟨j,h⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨j.succ,h⟩

/-- Uniform padded slots in P, precisely the slots in E are witnesses. -/
noncomputable def padded (P E : Finset ℕ) (n : ℕ) (f : Finset ℕ → ℝ) :=
  average (fun w : Tape n P => f (observed P w ∩ E))

theorem thinning (P E : Finset ℕ) (hE : E ⊆ P) (hP : P.Nonempty) (hV : E.Nonempty)
    (n : ℕ) (f : Finset ℕ → ℝ) :
    padded P E n f = bin (E.card / (P.card : ℝ)) n
      (fun j => average (fun w : Tape j E => f (observed E w))) := by
  classical
  let p := E.card / (P.card : ℝ)
  -- Append an independent padded slot after the other n positions.
  have hstep (n : ℕ) (F : Finset ℕ → ℝ) :
      padded P E (n+1) F = padded P E n
        (fun I => (1-p)*F I + p*average (fun a : E => F (insert a.val I))) := by
    unfold padded
    rw [average_cons]
    simp_rw [observed_cons]
    unfold average
    simp_rw [← Finset.sum_div]
    rw [Finset.sum_comm]
    have hinner (w : Tape n P) :
        (∑ a : P, F (insert a.val (observed P w) ∩ E)) =
          (P.card - E.card : ℕ) * F (observed P w ∩ E) +
          ∑ a : E, F (insert a.val (observed P w ∩ E)) := by
      rw [Finset.sum_coe_sort P (fun a => F (insert a (observed P w) ∩ E)),
        Finset.sum_coe_sort E (fun a => F (insert a (observed P w ∩ E)))]
      rw [← Finset.sum_sdiff hE]
      have hin (a : ℕ) (ha : a ∈ E) : insert a (observed P w) ∩ E =
          insert a (observed P w ∩ E) := by
        ext x; by_cases hx : x = a <;> simp [hx, ha]
      have hout (a : ℕ) (ha : a ∈ P \ E) : insert a (observed P w) ∩ E =
          observed P w ∩ E := by
        have hn := (Finset.mem_sdiff.mp ha).2
        ext x; by_cases hx : x = a <;> simp [hx, hn]
      rw [Finset.sum_congr rfl (fun a ha => congrArg F (hout a ha)),
          Finset.sum_congr rfl (fun a ha => congrArg F (hin a ha))]
      simp [Finset.card_sdiff_of_subset hE]
    simp_rw [hinner]
    have hpR : (P.card : ℝ) ≠ 0 := by exact_mod_cast hP.card_pos.ne'
    have hvR : (E.card : ℝ) ≠ 0 := by exact_mod_cast hV.card_pos.ne'
    have hEP := Finset.card_le_card hE
    simp only [Fintype.card_coe, Nat.cast_sub hEP, p]
    rw [div_right_comm, Finset.sum_div]
    apply congrArg (fun x : ℝ => x / _)
    apply Finset.sum_congr rfl
    intro w _
    field_simp
  induction n generalizing f with
  | zero =>
    have h0 (G : Finset ℕ) (w : Tape 0 G) : observed G w = ∅ := by
      ext j; simp [observed]
    simp [padded, bin, h0, average, Tape]
  | succ n ih =>
    rw [hstep, ih]
    -- Conditional uniform draws compose by inserting one additional witness.
    let F := fun j => average (fun w : Tape j E => f (observed E w))
    have ha (j : ℕ) :
        average (fun w : Tape j E =>
          (1-p)*f (observed E w) + p*average (fun a : E => f (insert a.val (observed E w)))) =
        (1-p)*F j + p*F (j+1) := by
      dsimp [F]
      rw [average_cons j]
      simp_rw [observed_cons]
      unfold average
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp_rw [← Finset.sum_div]
      rw [Finset.sum_comm (s := (univ : Finset (Tape j E)))]
      ring
    simp_rw [ha]
    rw [bin_add, bin_mul, bin_mul]
    rfl

end OptimalSorting.SampleCount
