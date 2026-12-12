import GeneralizedSorting.MachineTrialFinish
import GeneralizedSorting.BitProgramRun

namespace GeneralizedSorting.Machine

def trialCode : Code 12 := .seq trialReadCode trialFinishCode
def trialBudget (m : ℕ) : ℕ := 30 * m ^ 2 + 56 * m + 55

theorem acceptBelow_nat {m B : ℕ} (z : Fin B) :
    (acceptBelow m z).map Fin.val = if z.val < m then some z.val else none := by
  unfold acceptBelow
  split_ifs <;> rfl

/-- A full trial computes its own bit count and acceptance predicate. -/
theorem trialCode_exec (m : ℕ) (digits : Fin (rejectionBits m) → Fin 2)
    (tail : List Data) (s : Store 12) (h7 : s 7 = Data.unary m)
    (h8 : s 8 = Data.list ((List.ofFn digits).map (fun b => Data.unary b.val) ++ tail)) :
    ∃ out c, Exec trialCode s out c ∧ c ≤ trialBudget m ∧
      out 10 = Data.optionUnary ((acceptBelow m (binaryValue digits)).map Fin.val) ∧
      out 8 = Data.list tail := by
  obtain ⟨mid, cr, hr, hcr, hm1, hm4⟩ := trialReadCode_exec m digits tail s h7 h8
  obtain ⟨out, cf, hf, hcf, ho10, ho8⟩ := trialFinishCode_exec (binaryValue digits).val m tail mid
    hm1 hm4 ((hr.frame 7 (by decide)).trans h7)
  refine ⟨out, 1 + cr + cf, Exec.seq hr hf, ?_, ?_, ho8⟩
  · have hz := (binaryValue digits).isLt
    have hb := rejectionRange_le_twice_add_one m
    change 2 ^ rejectionBits m ≤ 2 * m + 1 at hb
    dsimp [trialBudget]
    omega
  · simpa only [acceptBelow_nat] using ho10

end GeneralizedSorting.Machine
