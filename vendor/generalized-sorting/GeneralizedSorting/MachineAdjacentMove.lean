import GeneralizedSorting.MachineAdjacentUpdate

namespace GeneralizedSorting.Machine

def adjacentDecide : Code 18 := .branch 17 adjacentWrites .skip

theorem adjacentDecide_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (x : Extension Q)
    (k : Fin (N - 1)) (s : Store 18)
    (h9 : s 9 = Data.list (rankValues x.val)) (h10 : s 10 = Data.unary k.val)
    (h13 : s 13 = Data.unary (x.val.symm ⟨k.val, by omega⟩).val)
    (h14 : s 14 = Data.unary (x.val.symm ⟨k.val + 1, by omega⟩).val)
    (h15 : s 15 = Data.unary (k.val + 1))
    (h17 : s 17 = Data.bit (decide ((x.val.symm ⟨k.val, by omega⟩,
      x.val.symm ⟨k.val + 1, by omega⟩) ∈ Q))) :
    ∃ out c, Exec adjacentDecide s out c ∧ c ≤ 28 * N + 28 ∧
      out 9 = Data.list (rankValues (adjacentMove Q k x).val) := by
  by_cases h : (x.val.symm ⟨k.val, by omega⟩, x.val.symm ⟨k.val + 1, by omega⟩) ∈ Q
  · refine ⟨s, 2, Exec.branch_pair (by simpa [h, Data.bit] using h17) (Exec.skip s), by omega, ?_⟩
    simpa only [adjacentMove_eq_of_forbidden Q x k h] using h9
  · obtain ⟨out, c, he, hc, ho⟩ := adjacentWrites_exec x.val k s h9 h10 h13 h14 h15
    refine ⟨out, 1 + c, Exec.branch_nil (by simpa [h, Data.bit] using h17) he, by omega, ?_⟩
    simpa only [adjacentMove_val_of_allowed Q x k h] using ho

def adjacentMoveCode : Code 18 := .seq adjacentLocate (.seq adjacentArc adjacentDecide)
def adjacentMoveBudget (N : ℕ) : ℕ := 14 * N ^ 2 + 64 * N + 92

/-- The compatibility witness is a proof invariant, never runtime input. -/
theorem adjacentMoveCode_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (x : Extension Q)
    (k : Fin (N - 1)) (s : Store 18)
    (h8 : s 8 = columnsData (directedColumns Q)) (h9 : s 9 = Data.list (rankValues x.val))
    (h10 : s 10 = Data.unary k.val) (h11 : s 11 = Data.unary N) :
    ∃ out c, Exec adjacentMoveCode s out c ∧ c ≤ adjacentMoveBudget N ∧
      out 9 = Data.list (rankValues (adjacentMove Q k x).val) := by
  let lo : Fin N := ⟨k.val, by omega⟩
  let hi : Fin N := ⟨k.val + 1, by omega⟩
  obtain ⟨a, ca, ha, hca, ha13, ha14, ha15, _⟩ := adjacentLocate_exec x.val k s h9 h10 h11
  obtain ⟨b, hb, hb17⟩ := adjacentArc_exec Q (x.val.symm lo) (x.val.symm hi) a
    ((ha.frame 8 (by decide)).trans h8) ha13 ha14
  obtain ⟨out, co, ho, hco, ho9⟩ := adjacentDecide_exec Q x k b
    ((hb.frame 9 (by decide)).trans ((ha.frame 9 (by decide)).trans h9))
    ((hb.frame 10 (by decide)).trans ((ha.frame 10 (by decide)).trans h10))
    ((hb.frame 13 (by decide)).trans ha13) ((hb.frame 14 (by decide)).trans ha14)
    ((hb.frame 15 (by decide)).trans ha15) hb17
  refine ⟨out, ca + (4 * (x.val.symm lo).val + 4 * (x.val.symm hi).val + 19) + co + 2, ?_, ?_, ho9⟩
  · have hh := Exec.seq ha (Exec.seq hb ho)
    convert hh using 1
    omega
  · have hlo := (x.val.symm lo).isLt
    have hhi := (x.val.symm hi).isLt
    simp only [adjacentMoveBudget, pow_two]
    nlinarith

/-- Bit18 controls laziness; all ordinary data remain in their original slots. -/
def extensionStepCode : Code 19 := .branch 18 .skip (adjacentMoveCode.rename Fin.castSucc)
def extensionStepBudget (N : ℕ) : ℕ := adjacentMoveBudget N + 1

theorem extensionStepCode_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (x : Extension Q)
    (choice : ExtensionChoice N) (s : Store 19)
    (h8 : s 8 = columnsData (directedColumns Q)) (h9 : s 9 = Data.list (rankValues x.val))
    (h10 : s 10 = Data.unary choice.1.1.val) (h11 : s 11 = Data.unary N)
    (h18 : s 18 = Data.bit choice.2) :
    ∃ out c, Exec extensionStepCode s out c ∧ c ≤ extensionStepBudget N ∧
      out 9 = Data.list (rankValues (extensionStep Q choice x).val) := by
  cases hc : choice.2 with
  | false =>
    refine ⟨s, 2, Exec.branch_nil (by simpa [hc, Data.bit] using h18) (Exec.skip s), ?_, ?_⟩
    · simp [extensionStepBudget, adjacentMoveBudget]
    · simpa [extensionStep, hc] using h9
  | true =>
    obtain ⟨small, c, he, hb, ho⟩ := adjacentMoveCode_exec Q x choice.1.1 (s ∘ Fin.castSucc) h8 h9 h10 h11
    obtain ⟨out, hout, hp⟩ := he.rename Fin.castSucc (Fin.castSucc_injective 18) s rfl
    refine ⟨out, 1 + c, Exec.branch_pair (by simpa [hc, Data.bit] using h18) hout, by simpa [extensionStepBudget, Nat.add_comm] using Nat.add_le_add_right hb 1, ?_⟩
    simpa [extensionStep, hc] using (congrFun hp 9).trans ho

end GeneralizedSorting.Machine
