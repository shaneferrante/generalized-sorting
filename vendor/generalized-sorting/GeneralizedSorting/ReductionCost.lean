import GeneralizedSorting.ReductionAccuracy

/-! A reciprocal potential sums actual round costs geometrically. Public size
checks make this a query cap on all executions, not merely on the good event.
-/

namespace GeneralizedSorting

def reductionQueryScale (N C : ℕ) : ℕ :=
  reduceQueryConstant C * N ^ 3 * (Nat.clog 2 (N + 1)) ^ 2

noncomputable def reductionBudget (N C M m : ℕ) : ℝ :=
  if m ≤ M then 0 else (reductionQueryScale N C : ℝ) * (2 / M - 1 / m)

theorem reductionBudget_nonneg (N C M m : ℕ) (hM : 0 < M) : 0 ≤ reductionBudget N C M m := by
  unfold reductionBudget
  split_ifs with hm
  · exact le_rfl
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hm' : (M : ℝ) ≤ m := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hm))
    have hi := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hM' hm'
    apply mul_nonneg (by positivity)
    have hz : (0 : ℝ) ≤ 1 / M := by positivity
    rw [show (2 : ℝ) / M = 1 / M + 1 / M by ring]
    linarith

theorem reductionBudget_step {N C M m b : ℕ} (hM : 0 < M) (hm : M < m) (hb : 2 * b ≤ m) :
    reductionBudget N C M b ≤ (reductionQueryScale N C : ℝ) * (2 / M - 2 / m) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hm' : (0 : ℝ) < m := by exact_mod_cast (lt_trans hM hm)
  have hMm : (M : ℝ) ≤ m := by exact_mod_cast hm.le
  have hi := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hM' hMm
  unfold reductionBudget
  split_ifs with hstop
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr hi)
  · have hb' : (0 : ℝ) < b := by exact_mod_cast (lt_trans hM (Nat.lt_of_not_ge hstop))
    have hdiv : (2 : ℝ) / m ≤ 1 / b := by
      apply (div_le_div_iff₀ hm' hb').mpr
      simpa using (show (2 : ℝ) * b ≤ m by exact_mod_cast hb)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem reduceProgram_queries_scale {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (C : ℕ) (Q : Finset (Fin N × Fin N)) (hn : 0 < N) (hm : 0 < entry.arcs.card) :
    ((reduceProgram entry ((N + 1) ^ C) Q).queryCount : ℝ) ≤
      (reductionQueryScale N C : ℝ) / entry.arcs.card := by
  apply (reduceProgram_queries entry C Q hn hm).trans_eq
  simp only [reductionQueryScale, Nat.cast_mul, Nat.cast_pow]
  ring

theorem reduceRounds_queries_sharp {N : ℕ} {G : Input N} (M C fuel : ℕ)
    (entry : PredictedEdges G) (Q : Finset (Fin N × Fin N)) (hn : 0 < N) (hM : 0 < M) :
    ((reduceRounds M ((N + 1) ^ C) fuel entry Q).queryCount : ℝ) ≤
      reductionBudget N C M entry.arcs.card := by
  induction fuel generalizing entry Q with
  | zero =>
    have hz := reductionBudget_nonneg N C M entry.arcs.card hM
    unfold reduceRounds
    split_ifs <;> simpa [QueryProgram.queryCount] using hz
  | succ fuel ih =>
    by_cases hstop : entry.arcs.card ≤ M
    · simp [reduceRounds, hstop, QueryProgram.queryCount, reductionBudget]
    · let f : ReduceOutput G → QueryProgram G (ReduceOutput G) := fun out =>
        if out.finished = true ∧ 2 * out.leftover.arcs.card ≤ entry.arcs.card then
          (reduceRounds M ((N + 1) ^ C) fuel out.leftover out.known).map (reduceJoin out)
        else .ret { out with finished := false }
      have hm : M < entry.arcs.card := Nat.lt_of_not_ge hstop
      have hm' : 0 < entry.arcs.card := lt_trans hM hm
      have hB : 0 ≤ (reductionQueryScale N C : ℝ) * (2 / M - 2 / entry.arcs.card) := by
        have hh := reductionBudget_step (N := N) (C := C) hM hm (by omega : 2 * 0 ≤ entry.arcs.card)
        simpa [reductionBudget] using hh
      have hf : ∀ out, ((f out).queryCount : ℝ) ≤
          (reductionQueryScale N C : ℝ) * (2 / M - 2 / entry.arcs.card) := by
        intro out
        unfold f
        split_ifs with hc
        · have hmap : (((reduceRounds M ((N + 1) ^ C) fuel out.leftover out.known).map
              (reduceJoin out)).queryCount : ℝ) ≤
              ((reduceRounds M ((N + 1) ^ C) fuel out.leftover out.known).queryCount : ℝ) := by
            exact_mod_cast QueryProgram.map_queries_le _ _
          exact hmap.trans ((ih out.leftover out.known).trans (reductionBudget_step hM hm hc.2))
        · simpa [QueryProgram.queryCount] using hB
      have hb := QueryProgram.bind_queries_real (reduceProgram entry ((N + 1) ^ C) Q) f _ hf
      have hq := reduceProgram_queries_scale entry C Q hn hm'
      simp only [reduceRounds, if_neg hstop]
      change ((QueryProgram.bind _ f).queryCount : ℝ) ≤ _
      apply hb.trans
      apply (add_le_add_right hq _).trans_eq
      rw [reductionBudget, if_neg hstop]
      ring

theorem reduceRounds_queries {N : ℕ} {G : Input N} (M C fuel : ℕ)
    (entry : PredictedEdges G) (Q : Finset (Fin N × Fin N)) (hn : 0 < N) (hM : 0 < M) :
    ((reduceRounds M ((N + 1) ^ C) fuel entry Q).queryCount : ℝ) ≤
      2 * (reductionQueryScale N C : ℝ) / M := by
  apply (reduceRounds_queries_sharp M C fuel entry Q hn hM).trans
  unfold reductionBudget
  split_ifs
  · positivity
  · have hz : (0 : ℝ) ≤ (reductionQueryScale N C : ℝ) * (1 / entry.arcs.card) := by positivity
    calc
      _ = 2 * (reductionQueryScale N C : ℝ) / M -
          (reductionQueryScale N C : ℝ) * (1 / entry.arcs.card) := by ring
      _ ≤ _ := sub_le_self _ hz

end GeneralizedSorting
