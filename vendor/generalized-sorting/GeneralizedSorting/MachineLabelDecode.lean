import GeneralizedSorting.MachineBoundaryBuild
import GeneralizedSorting.MachineHalve

namespace GeneralizedSorting.Machine

def labelTableRegisters : Fin 12 → Fin 14 := Fin.castLE (by decide)
def labelHalveRegisters : Fin 4 → Fin 14 := ![0, 1, 13, 2]
def labelLookupRegisters : Fin 3 → Fin 14 := ![0, 1, 10]
theorem labelTableRegisters_injective : Function.Injective labelTableRegisters := by decide
theorem labelHalveRegisters_injective : Function.Injective labelHalveRegisters := by decide
theorem labelLookupRegisters_injective : Function.Injective labelLookupRegisters := by decide

/-- N11 and label12 are public unary inputs; output boundary10 and bit13. -/
def labelDecodeCode : Code 14 := .seq (boundaryTableCode.rename labelTableRegisters)
  (.seq (.op (.copy 0 12)) (.seq (halveCode.rename labelHalveRegisters)
    (.seq (.op (.copy 0 1)) (.seq (.op (.copy 1 6)) (lookupCode.rename labelLookupRegisters)))))
def labelDecodeBudget (N : ℕ) : ℕ := 32 * N ^ 3 + 16 * N ^ 2 + 16 * N + 31

theorem labelDecodeCode_exec {N : ℕ} (label : Fin (extensionLabelCount N)) (s : Store 14)
    (h11 : s 11 = Data.unary N) (h12 : s 12 = Data.unary label.val) :
    ∃ out c, Exec labelDecodeCode s out c ∧ c ≤ labelDecodeBudget N ∧
      out 10 = Data.unary ((extensionLabelEquiv N).symm label).1.1.val ∧
      out 13 = Data.bit ((extensionLabelEquiv N).symm label).2 := by
  obtain ⟨small, ct, ht, hct, ht6⟩ := boundaryTableCode_exec N (s ∘ labelTableRegisters) h11
  obtain ⟨a, ha, hap⟩ := ht.rename labelTableRegisters labelTableRegisters_injective s rfl
  have ha6 : a 6 = Data.list (boundaryTable N) := (congrFun hap 6).trans ht6
  have ha12 := (ha.frame 12 (by decide)).trans h12
  let b := (Op.copy (0 : Fin 14) 12).apply a
  obtain ⟨smallHalf, ch, hh, hch, hh1, hh2⟩ := halveCode_exec label.val (b ∘ labelHalveRegisters)
    (by simpa [b, Op.apply, labelHalveRegisters] using ha12)
  obtain ⟨d, hd, hdp⟩ := hh.rename labelHalveRegisters labelHalveRegisters_injective b rfl
  have hd1 : d 1 = Data.unary (label.val / 2) := (congrFun hdp 1).trans hh1
  have hd13 : d 13 = Data.bit (label.val % 2 == 1) := (congrFun hdp 2).trans hh2
  have hd6 : d 6 = Data.list (boundaryTable N) := by simpa [b, Op.apply] using (hd.frame 6 (by decide)).trans ha6
  let e := (Op.copy (0 : Fin 14) 1).apply d
  let f := (Op.copy (1 : Fin 14) 6).apply e
  obtain ⟨smallOut, hl, hl2, _, _⟩ := lookupCode_exec (label.val / 2) (boundaryTable N) (f ∘ labelLookupRegisters)
    (by simpa [f, e, Op.apply, labelLookupRegisters] using hd1)
    (by simpa [f, e, Op.apply, labelLookupRegisters] using hd6)
  obtain ⟨out, ho, hop⟩ := hl.rename labelLookupRegisters labelLookupRegisters_injective f rfl
  refine ⟨out, ct + ch + 4 * (label.val / 2) + 11, ?_, ?_, ?_, ?_⟩
  · have he := Exec.seq ha (Exec.seq (Exec.op (.copy 0 12) a) (Exec.seq hd
      (Exec.seq (Exec.op (.copy 0 1) d) (Exec.seq (Exec.op (.copy 1 6) e) ho))))
    convert he using 1
    omega
  · have hj := label.isLt
    have hn := extensionLabelCount_le N
    have hhalf := Nat.div_mul_le_self label.val 2
    simp only [boundaryTableBudget] at hct
    simp only [labelDecodeBudget]
    omega
  · exact ((congrFun hop 2).trans hl2).trans (boundaryTable_decode label).1
  · have he : out 13 = Data.bit (label.val % 2 == 1) := by
      simpa [f, e, Op.apply] using (ho.frame 13 (by decide)).trans hd13
    simpa only [(boundaryTable_decode label).2] using he

end GeneralizedSorting.Machine
