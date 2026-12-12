import GeneralizedSorting.RejectionTrial

/-! Bounded retry semantics. Each trial uses fresh bits; none is an explicit
failure outcome. Equal successful point masses are preserved by every retry.
-/

namespace GeneralizedSorting

noncomputable def retryNone {α : Type*} (trial : PMF (Option α)) : ℕ → PMF (Option α)
  | 0 => PMF.pure none
  | t + 1 => trial.bind (fun value => value.elim (retryNone trial t) (fun a => PMF.pure (some a)))

theorem retryNone_none_step {α : Type*} [Fintype α] (trial : PMF (Option α)) (t : ℕ) :
    retryNone trial (t + 1) none = trial none * retryNone trial t none := by
  classical
  simp [retryNone, PMF.bind_apply, tsum_fintype, Fintype.sum_option, PMF.pure_apply]

theorem retryNone_some_step {α : Type*} [Fintype α] (trial : PMF (Option α))
    (t : ℕ) (a : α) :
    retryNone trial (t + 1) (some a) = trial none * retryNone trial t (some a) + trial (some a) := by
  classical
  simp [retryNone, PMF.bind_apply, tsum_fintype, Fintype.sum_option,
    PMF.pure_apply, mul_ite]

theorem retryNone_failure {α : Type*} [Fintype α] (trial : PMF (Option α)) (t : ℕ) :
    retryNone trial t none = trial none ^ t := by
  induction t with
  | zero => simp [retryNone, PMF.pure_apply]
  | succ t ih => rw [retryNone_none_step, ih, pow_succ]; ac_rfl

theorem retryNone_uniform_success {α : Type*} [Fintype α] (trial : PMF (Option α))
    (heq : ∀ a b, trial (some a) = trial (some b)) (t : ℕ) :
    ∀ a b, retryNone trial t (some a) = retryNone trial t (some b) := by
  induction t with
  | zero => intro a b; simp [retryNone, PMF.pure_apply]
  | succ t ih =>
    intro a b
    rw [retryNone_some_step, retryNone_some_step, heq a b, ih a b]

noncomputable def boundedUniform (m trials : ℕ) : PMF (Option (Fin m)) :=
  retryNone (rejectionTrial m) trials

theorem boundedUniform_failure (m trials : ℕ) (hm : 0 < m) :
    (boundedUniform m trials none).toReal ≤ (1 / 2 : ℝ) ^ trials := by
  rw [boundedUniform, retryNone_failure, ENNReal.toReal_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (rejectionTrial_failure_le_half m hm) trials

theorem boundedUniform_equal_success (m trials : ℕ) (a b : Fin m) :
    boundedUniform m trials (some a) = boundedUniform m trials (some b) :=
  retryNone_uniform_success (rejectionTrial m)
    (fun a b => by rw [rejectionTrial_some, rejectionTrial_some]) trials a b

end GeneralizedSorting
