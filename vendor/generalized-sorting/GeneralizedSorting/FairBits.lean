import GeneralizedSorting.OneStepContraction
import Mathlib.Algebra.BigOperators.Fin

/-! Finite sequential fair-bit semantics and an executable binary conversion.
Uniform vectors are proved to equal the law of independent sequential draws;
they are not assumed to be a single unit-cost random operation.
-/

namespace GeneralizedSorting

theorem uniform_map_equiv {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]
  have heq : ∀ a, b = e a ↔ a = e.symm b := fun a => by
    constructor
    · intro h
      exact (e.symm_apply_eq.mpr h).symm
    · intro h
      simp [h]
  simp_rw [heq]
  simp

theorem uniform_pair {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype α).bind
      (fun a => (PMF.uniformOfFintype β).map (fun b => (a, b))) =
    PMF.uniformOfFintype (α × β) := by
  classical
  ext xy
  rcases xy with ⟨a, b⟩
  have hm : ∀ a' : α,
      ((PMF.uniformOfFintype β).map (fun b' => (a', b'))) (a, b) =
        if a' = a then (PMF.uniformOfFintype β) b else 0 := by
    intro a'
    by_cases ha : a' = a
    · subst a'
      rw [if_pos rfl, PMF.map_apply]
      simp only [Prod.mk.injEq, true_and]
      rw [tsum_eq_single b]
      · simp
      · intro b' hb'
        simp [Ne.symm hb']
    · simp [PMF.map_apply, ha, Ne.symm ha]
  simp only [PMF.bind_apply]
  simp_rw [hm]
  simp [PMF.uniformOfFintype_apply, mul_ite, ENNReal.mul_inv]

noncomputable def fairBits : (bits : ℕ) → PMF (Fin bits → Fin 2)
  | 0 => PMF.pure (fun i => i.elim0)
  | bits + 1 => (PMF.uniformOfFintype (Fin 2)).bind
      (fun b => (fairBits bits).map (fun rest => Fin.cons b rest))

theorem fairBits_uniform (bits : ℕ) : fairBits bits = PMF.uniformOfFintype (Fin bits → Fin 2) := by
  induction bits with
  | zero =>
    ext f
    have hf : f = (fun i => i.elim0) := Subsingleton.elim _ _
    simp [fairBits, PMF.pure_apply, PMF.uniformOfFintype_apply, hf]
  | succ bits ih =>
    rw [fairBits, ih]
    calc
      _ = (PMF.uniformOfFintype (Fin 2 × (Fin bits → Fin 2))).map
          (Fin.consEquiv (fun _ => Fin 2)) := by
        rw [← uniform_pair, PMF.map_bind]
        simp_rw [PMF.map_comp]
        rfl
      _ = _ := uniform_map_equiv _

/-- The forward map is an explicit finite sum of binary digits. -/
def binaryValue {bits : ℕ} (digits : Fin bits → Fin 2) : Fin (2 ^ bits) :=
  finFunctionFinEquiv digits

theorem binaryValue_formula {bits : ℕ} (digits : Fin bits → Fin 2) :
    (binaryValue digits).val = ∑ i : Fin bits, (digits i).val * 2 ^ i.val := rfl

theorem fairBits_binary_uniform (bits : ℕ) :
    (fairBits bits).map binaryValue = PMF.uniformOfFintype (Fin (2 ^ bits)) := by
  rw [fairBits_uniform]
  exact uniform_map_equiv finFunctionFinEquiv

end GeneralizedSorting
