import GeneralizedSorting.MachineTrial
import GeneralizedSorting.BitTapeSegment

namespace GeneralizedSorting.Machine

/-- Finite unread segment with an arbitrary suffix. This is a representation,
not a runtime call to the specification tape function. -/
def tapeData (tape : ℕ → Fin 2) (offset finish : ℕ) (tail : List Data) : Data :=
  Data.list ((bitSegment tape offset (finish - offset)).map (fun b => Data.unary b.val) ++ tail)

theorem trialCode_tape (m : ℕ) (tape : ℕ → Fin 2) (offset finish : ℕ) (tail : List Data)
    (hspace : offset + rejectionBits m ≤ finish) (s : Store 12)
    (h7 : s 7 = Data.unary m) (h8 : s 8 = tapeData tape offset finish tail) :
    ∃ out c, Exec trialCode s out c ∧ c ≤ trialBudget m ∧
      out 10 = Data.optionUnary (((trialProgram m).run tape offset).1.map Fin.val) ∧
      out 8 = tapeData tape ((trialProgram m).run tape offset).2 finish tail := by
  let digits := fun i : Fin (rejectionBits m) => tape (offset + i.val)
  let suffix := (bitSegment tape (offset + rejectionBits m) (finish - (offset + rejectionBits m))).map
    (fun b => Data.unary b.val) ++ tail
  have hin : s 8 = Data.list ((List.ofFn digits).map (fun b => Data.unary b.val) ++ suffix) := by
    rw [h8, tapeData, bitSegment_split tape offset (rejectionBits m) finish hspace,
      List.map_append, List.append_assoc, bitSegment_ofFn]
  obtain ⟨out, c, he, hc, ho10, ho8⟩ := trialCode_exec m digits suffix s h7 hin
  refine ⟨out, c, he, hc, ?_, ?_⟩
  · simpa only [trialProgram_run] using ho10
  · simpa only [trialProgram_run, tapeData] using ho8

end GeneralizedSorting.Machine
