import GeneralizedSorting.RepairStep

/-! Actual bounded repair loop. Exhausted fuel or rejection failure returns
none. All successful outputs satisfy the full processed invariant. The fuel
sufficiency and probability of returning an output remain separate theorems.
-/

namespace GeneralizedSorting

open Finset

def repairLoop {N : ℕ} {G : Input N} (P : PredictedEdges G) (trials : ℕ) :
    ℕ → RepairState N → QueryProgram G (Option (RepairState N))
  | 0, s => if s.processed = univ then .ret (some s) else .ret none
  | fuel + 1, s =>
    if s.processed = univ then .ret (some s)
    else (repairStep P trials s).bind (fun out =>
      match out with
      | none => .ret none
      | some next => repairLoop P trials fuel next)

theorem repairLoop_support {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (trials fuel : ℕ) (s : RepairState N) (hs : RepairInvariant P h s) (out : RepairState N)
    (ho : some out ∈ ((repairLoop P trials fuel s).law (fun q => q.answer h)).support) :
    RepairInvariant P h out ∧ out.processed = univ := by
  induction fuel generalizing s with
  | zero =>
    simp only [repairLoop] at ho
    split at ho
    next ha =>
      simp only [QueryProgram.law, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
      subst out
      exact ⟨hs, ha⟩
    next ha => simp [QueryProgram.law] at ho
  | succ fuel ih =>
    simp only [repairLoop] at ho
    split at ho
    next ha =>
      simp only [QueryProgram.law, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
      subst out
      exact ⟨hs, ha⟩
    next ha =>
      rw [QueryProgram.law_bind] at ho
      obtain ⟨mid, hm, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
      cases mid with
      | none => simp [QueryProgram.law] at ho
      | some mid => exact ih mid (repairStep_support P h trials s hs mid hm) ho

theorem repairLoop_queries {N : ℕ} {G : Input N} (P : PredictedEdges G) (trials fuel : ℕ)
    (s : RepairState N) : (repairLoop P trials fuel s).queryCount ≤ 2 * fuel := by
  induction fuel generalizing s with
  | zero => unfold repairLoop; split <;> exact le_rfl
  | succ fuel ih =>
    unfold repairLoop
    split
    · exact Nat.zero_le _
    · apply (QueryProgram.bind_queries_le _ _ (2 * fuel) ?_).trans
      · have hs := repairStep_queries P trials s
        omega
      · intro next
        cases next with
        | none => exact Nat.zero_le _
        | some next => exact ih next

theorem repairLoop_bits {N : ℕ} {G : Input N} (P : PredictedEdges G) (trials fuel : ℕ)
    (s : RepairState N) :
    (repairLoop P trials fuel s).bitCount ≤ fuel * (trials * rejectionBits (N ^ 2)) := by
  induction fuel generalizing s with
  | zero => unfold repairLoop; split <;> simp [QueryProgram.bitCount]
  | succ fuel ih =>
    unfold repairLoop
    split
    · exact Nat.zero_le _
    · apply (QueryProgram.bind_bits_le _ _ (fuel * (trials * rejectionBits (N ^ 2))) ?_).trans
      · have hs := repairStep_bits P trials s
        nlinarith
      · intro next
        cases next with
        | none => exact Nat.zero_le _
        | some next => exact ih next

end GeneralizedSorting
