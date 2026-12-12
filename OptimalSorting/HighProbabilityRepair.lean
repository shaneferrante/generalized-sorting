import OptimalSorting.RepairEstimate
import GeneralizedSorting.CappedRepair

/-! The repair attempt charges every legal comparison and uses an explicit error
allowance. The allowance may be any public integer, including a constant times
n L. Confidence controls only the logarithmic term of the query cap. -/
namespace OptimalSorting.HighProbability
open Model GeneralizedSorting Finset Phases
variable {n : ℕ} {G : Graph n}

def repairCap (n confidence allowance : ℕ) :=
  2 * (allowance + n) + 2 * n * repairRecordThreshold n confidence

def repairAttempt (pred : Edge G → Bool) (confidence allowance : ℕ) :=
  cappedRepair (Repair.prediction pred) (repairTrials n confidence) (repairFuel n)
    (repairCap n confidence allowance)

theorem repair_attempt_queries (pred : Edge G → Bool) (confidence allowance : ℕ) :
    (repairAttempt pred confidence allowance).queryCount ≤ repairCap n confidence allowance := by
  unfold repairAttempt cappedRepair
  exact (QueryProgram.map_queries_le ..).trans (QueryProgram.limit_queries ..)

theorem repair_attempt_failure (h : Hidden G) (pred : Edge G → Bool) (confidence allowance : ℕ)
    (accuracy : Schedule.errorCount h (Repair.allEdges G) pred ≤ allowance) :
    (((repairAttempt pred confidence allowance).law (fun q => q.answer (Repair.hidden h))) none).toReal ≤
      2 * (((n+1 : ℕ) : ℝ)^confidence)⁻¹ := by
  classical
  let P := Repair.prediction pred
  let H := Repair.hidden h
  let trials := repairTrials n confidence
  let fuel := repairFuel n
  let T := repairRecordThreshold n confidence
  let tr := repairTraceLaw P H trials fuel (some (repairInitial P))
  let cap := repairCap n confidence allowance
  have higher : eventProbability tr (univ.filter (fun z => z.1.isSome ∧ cap < z.2.2.val)) ≤
      eventProbability tr (univ.filter (fun z => z.1.isSome ∧ ∃ u, T ≤ (z.2.1 u).val)) := by
    apply finiteExpect_mono_support
    intro z hz
    by_cases bad : z.1.isSome ∧ cap < z.2.2.val
    · obtain ⟨state,hs⟩ := Option.isSome_iff_exists.mp bad.1
      have high : ∃ u, T ≤ (z.2.1 u).val := by
        by_contra! low
        have marks : repairTraceMarks z ≤ n*T := by
          simpa [repairTraceMarks] using sum_le_sum (s := (univ : Finset (Fin n))) (fun u _ => (low u).le)
        have upper := repairTrace_queries P H trials fuel (Repair.prediction_covers pred) z hz state hs
        have errs : (arcErrors H P.arcs).card ≤ allowance := (Repair.prediction_error h pred).le.trans accuracy
        exact bad.2.not_ge (upper.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add_right errs n))
          (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 marks)))
      simp [bad, high]
    · simp only [mem_filter, mem_univ, true_and, bad, if_false]
      split <;> norm_num
  have tail := (repairTrace_union_tail P H trials fuel confidence (Repair.prediction_covers pred)).trans
    (repair_union_scale n confidence)
  have bound := cappedRepair_failure_le P H trials fuel cap (Repair.prediction_covers pred)
  have dead := repair_uncapped_failure P H confidence (Repair.prediction_covers pred)
  exact bound.trans ((add_le_add dead (higher.trans tail)).trans_eq (by ring))

theorem repair_cap_linear (n c a : ℕ) (hn : 2 ≤ n) :
    repairCap n c (a*n*L n) ≤ (2*a + 2*(c+6) + 2)*n*L n := by
  have logBound := Nat.clog_mono_right 2 (by omega : n+1 ≤ n+2)
  have logPos := two_le_L hn
  have t : repairRecordThreshold n c ≤ (c+6)*L n := Nat.mul_le_mul_left _ logBound
  have x := Nat.mul_le_mul_left (2*n) t
  have y := Nat.mul_le_mul_left (2*n) (show 1 ≤ L n by omega)
  unfold repairCap
  nlinarith only [x,y]

end OptimalSorting.HighProbability
