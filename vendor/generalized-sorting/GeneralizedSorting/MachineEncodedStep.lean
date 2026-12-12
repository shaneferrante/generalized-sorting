import GeneralizedSorting.MachineLabelDecode
import GeneralizedSorting.MachineAdjacentMove

namespace GeneralizedSorting.Machine

def encodedDecodeRegisters : Fin 14 → Fin 21 := Fin.castLE (by decide)
def encodedStepRegisters : Fin 19 → Fin 21 := Fin.castLE (by decide)
theorem encodedDecodeRegisters_injective : Function.Injective encodedDecodeRegisters := by decide
theorem encodedStepRegisters_injective : Function.Injective encodedStepRegisters := by decide

/-- Public Q19,current rank20,N11,label12; output rank9. -/
def encodedStepCode : Code 21 := .seq (labelDecodeCode.rename encodedDecodeRegisters)
  (.seq (.op (.copy 8 19)) (.seq (.op (.copy 9 20)) (.seq (.op (.copy 18 13))
    (extensionStepCode.rename encodedStepRegisters))))
def encodedStepBudget (N : ℕ) : ℕ := labelDecodeBudget N + extensionStepBudget N + 7

theorem encodedStepCode_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (x : Extension Q)
    (label : Fin (extensionLabelCount N)) (s : Store 21)
    (h19 : s 19 = columnsData (directedColumns Q)) (h20 : s 20 = Data.list (rankValues x.val))
    (h11 : s 11 = Data.unary N) (h12 : s 12 = Data.unary label.val) :
    ∃ out c, Exec encodedStepCode s out c ∧ c ≤ encodedStepBudget N ∧
      out 9 = Data.list (rankValues (extensionStep Q ((extensionLabelEquiv N).symm label) x).val) := by
  obtain ⟨small, cd, hd, hcd, hd10, hd13⟩ := labelDecodeCode_exec label (s ∘ encodedDecodeRegisters) h11 h12
  obtain ⟨a, ha, hap⟩ := hd.rename encodedDecodeRegisters encodedDecodeRegisters_injective s rfl
  have ha10 : a 10 = Data.unary ((extensionLabelEquiv N).symm label).1.1.val := (congrFun hap 10).trans hd10
  have ha13 : a 13 = Data.bit ((extensionLabelEquiv N).symm label).2 := (congrFun hap 13).trans hd13
  have ha19 := (ha.frame 19 (by decide)).trans h19
  have ha20 := (ha.frame 20 (by decide)).trans h20
  have ha11 := (ha.frame 11 (by decide)).trans h11
  let b := (Op.copy (8 : Fin 21) 19).apply a
  let d := (Op.copy (9 : Fin 21) 20).apply b
  let e := (Op.copy (18 : Fin 21) 13).apply d
  obtain ⟨smallOut, cs, hs, hcs, hs9⟩ := extensionStepCode_exec Q x ((extensionLabelEquiv N).symm label)
    (e ∘ encodedStepRegisters)
    (by simpa [e, d, b, Op.apply, encodedStepRegisters] using ha19)
    (by simpa [e, d, b, Op.apply, encodedStepRegisters] using ha20)
    (by simpa [e, d, b, Op.apply, encodedStepRegisters] using ha10)
    (by simpa [e, d, b, Op.apply, encodedStepRegisters] using ha11)
    (by simpa [e, d, b, Op.apply, encodedStepRegisters] using ha13)
  obtain ⟨out, ho, hop⟩ := hs.rename encodedStepRegisters encodedStepRegisters_injective e rfl
  refine ⟨out, cd + cs + 7, ?_, by dsimp [encodedStepBudget]; omega, (congrFun hop 9).trans hs9⟩
  have hh := Exec.seq ha (Exec.seq (Exec.op (.copy 8 19) a) (Exec.seq (Exec.op (.copy 9 20) b)
    (Exec.seq (Exec.op (.copy 18 13) d) ho)))
  convert hh using 1
  omega

theorem encodedStepBudget_polynomial (N : ℕ) :
    encodedStepBudget N = 32 * N ^ 3 + 30 * N ^ 2 + 80 * N + 131 := by
  simp only [encodedStepBudget, labelDecodeBudget, extensionStepBudget, adjacentMoveBudget]
  ring

end GeneralizedSorting.Machine
