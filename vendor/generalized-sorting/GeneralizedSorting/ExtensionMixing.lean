import GeneralizedSorting.OneStepContraction

/-! A quantitative event bound for the actual compatible-order chain.
The analysis-only coupling is selected classically; the sampled transition
remains exactly `extensionKernel`, using only public constraints.
-/

namespace GeneralizedSorting

noncomputable def extensionCoupling {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (hn : 2 ≤ N) : KernelCoupling (extensionKernel Q) where
  joint xy := labelCoupling Q xy.1 xy.2 (extension_label_contraction Q hn xy.1 xy.2).choose
  left xy := labelCoupling_left Q xy.1 xy.2 _
  right xy := labelCoupling_right Q xy.1 xy.2 _

theorem extensionCoupling_contracts {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (hn : 2 ≤ N) (xy : Extension Q × Extension Q) :
    finiteExpect ((extensionCoupling Q hn).joint xy)
      (fun uv => (transpositionDistance Q uv.1 uv.2 : ℝ)) ≤
      chainContraction N * (transpositionDistance Q xy.1 xy.2 : ℝ) := by
  change finiteExpect (labelCoupling Q xy.1 xy.2 _) _ ≤ _
  rw [labelCoupling_distance]
  exact (extension_label_contraction Q hn xy.1 xy.2).choose_spec

theorem extensionWalk_eq_kernelWalk {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (t : ℕ) (x : Extension Q) :
    extensionWalk Q t x = kernelWalk (extensionKernel Q) t x := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [extensionWalk, kernelWalk, ih]

theorem extensionWalk_event_bound {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] [Nonempty (Extension Q)] (hn : 2 ≤ N)
    (t : ℕ) (x : Extension Q) (A : Finset (Extension Q)) :
    |eventProbability (extensionWalk Q t x) A -
      eventProbability (PMF.uniformOfFintype (Extension Q)) A| ≤
      chainContraction N ^ t * (N : ℝ) ^ 2 := by
  classical
  rw [extensionWalk_eq_kernelWalk]
  apply finite_chain_event_bound (extensionKernel Q) (extensionCoupling Q hn)
    (PMF.uniformOfFintype (Extension Q)) (extensionKernel_stationary Q)
    (fun x y => (transpositionDistance Q x y : ℝ)) ((N : ℝ) ^ 2) (chainContraction N)
    (chainContraction_nonneg N hn)
  · intro x y
    positivity
  · intro x y hne
    exact_mod_cast transpositionDistance_pos Q hne
  · intro x y
    exact_mod_cast transpositionDistance_le_square Q x y
  · exact extensionCoupling_contracts Q hn

/-- A coarse algebraic geometric tail suffices for polynomial mixing.
No logarithm or real-valued runtime operation is needed for this schedule. -/
theorem geometric_reciprocal_bound (a : ℝ) (ha1 : a ≤ 1) (t : ℕ) :
    (1 - a) ^ t * (1 + (t : ℝ) * a) ≤ 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hp : 0 ≤ (1 - a) ^ t := pow_nonneg (by linarith) t
    have hsq : 0 ≤ (1 - a) ^ t * ((t : ℝ) + 1) * a ^ 2 := by positivity
    rw [pow_succ, Nat.cast_add_one]
    nlinarith

def mixingSteps (N precision : ℕ) : ℕ := precision * N ^ 5

/-- After precision*N^5 steps, every event differs from uniform by at most
1/precision. This intentionally coarse schedule is polynomial for fixed or
polynomial precision; it makes no bit-cost claim about label generation. -/
theorem extensionWalk_polynomial_mixing {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] [Nonempty (Extension Q)] (hn : 2 ≤ N)
    (precision : ℕ) (hp : 0 < precision) (x : Extension Q) (A : Finset (Extension Q)) :
    |eventProbability (extensionWalk Q (mixingSteps N precision) x) A -
      eventProbability (PMF.uniformOfFintype (Extension Q)) A| ≤ (precision : ℝ)⁻¹ := by
  have hm : (0 : ℝ) < chainMass N := by exact_mod_cast chainMass_pos N hn
  have hm1 : (1 : ℝ) ≤ chainMass N := by exact_mod_cast chainMass_pos N hn
  have hc : (chainMass N : ℝ) ≤ (N : ℝ) ^ 3 := by exact_mod_cast chainMass_le_cube N
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0 : ℝ) < precision := by exact_mod_cast hp
  have hinv : (chainMass N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  have hgeom := geometric_reciprocal_bound (chainMass N : ℝ)⁻¹ hinv (mixingSteps N precision)
  have hpow : 0 ≤ chainContraction N ^ mixingSteps N precision :=
    pow_nonneg (chainContraction_nonneg N hn) _
  have hinvid : (chainMass N : ℝ) * (chainMass N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hm)
  have htime : (precision : ℝ) * (N : ℝ) ^ 2 ≤
      1 + (mixingSteps N precision : ℝ) * (chainMass N : ℝ)⁻¹ := by
    have hi : 1 ≤ (N : ℝ) ^ 3 * (chainMass N : ℝ)⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (le_of_lt hm))]
    have hmul := mul_le_mul_of_nonneg_left hi
      (show 0 ≤ (precision : ℝ) * (N : ℝ) ^ 2 by positivity)
    simp only [mixingSteps, Nat.cast_mul, Nat.cast_pow] at *
    nlinarith
  have hprod := mul_le_mul_of_nonneg_left htime hpow
  change chainContraction N ^ mixingSteps N precision *
    (1 + (mixingSteps N precision : ℝ) * (chainMass N : ℝ)⁻¹) ≤ 1 at hgeom
  have hbound : chainContraction N ^ mixingSteps N precision * (N : ℝ) ^ 2 ≤
      (precision : ℝ)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hp0).mpr
    nlinarith
  exact (extensionWalk_event_bound Q hn _ x A).trans hbound

end GeneralizedSorting
