import GeneralizedSorting.MachineLabelCount
import GeneralizedSorting.MachineRetry
import GeneralizedSorting.MachineEncodedStep

namespace GeneralizedSorting.Machine

set_option maxRecDepth 4000

def sampleCountRegisters : Fin 12 → Fin 25 := Fin.castLE (by decide)
def sampleRetryRegisters : Fin 13 → Fin 25 := Fin.castLE (by decide)
def sampleStepRegisters : Fin 21 → Fin 25 := Fin.castLE (by decide)
theorem sampleCountRegisters_injective : Function.Injective sampleCountRegisters := by decide
theorem sampleRetryRegisters_injective : Function.Injective sampleRetryRegisters := by decide
theorem sampleStepRegisters_injective : Function.Injective sampleStepRegisters := by decide

def sampleFallbackCode : Code 25 := .branch 10 (.op (.clear 12)) (.op (.left 12 10))
theorem sampleFallbackCode_exec {N : ℕ} (hn : 2 ≤ N) (value : Option (Fin (extensionLabelCount N)))
    (s : Store 25) (h10 : s 10 = Data.optionUnary (value.map Fin.val)) :
    ∃ out, Exec sampleFallbackCode s out 2 ∧
      out 12 = Data.unary (value.getD (extensionFallback N hn)).val := by
  cases value with
  | none =>
    refine ⟨(Op.clear (12 : Fin 25)).apply s, Exec.branch_nil h10 (Exec.op _ _), ?_⟩
    simp [Op.apply, extensionFallback, Data.unary]
  | some v =>
    refine ⟨(Op.left (12 : Fin 25) 10).apply s, Exec.branch_pair h10 (Exec.op _ _), ?_⟩
    simp [Op.apply, h10, Data.optionUnary, Data.left]

/-- Public Q19,current rank20,N22,trials23,tape24; result9,unread tape24. -/
def sampleStepCode : Code 25 := .seq (.op (.copy 11 22))
  (.seq (labelCountCode.rename sampleCountRegisters) (.seq (.op (.copy 12 23))
    (.seq (.op (.copy 8 24)) (.seq (retryCode.rename sampleRetryRegisters)
      (.seq (.op (.copy 24 8)) (.seq sampleFallbackCode
        (.seq (.op (.copy 11 22)) (encodedStepCode.rename sampleStepRegisters))))))))
def sampleStepBudget (N t : ℕ) : ℕ :=
  labelCountBudget N + retryBudget (extensionLabelCount N) t + encodedStepBudget N + 15

theorem sampleStepCode_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (x : Extension Q)
    (hn : 2 ≤ N) (trials : ℕ) (tape : ℕ → Fin 2) (offset finish : ℕ) (tail : List Data)
    (hspace : offset + trials * rejectionBits (extensionLabelCount N) ≤ finish) (s : Store 25)
    (h19 : s 19 = columnsData (directedColumns Q)) (h20 : s 20 = Data.list (rankValues x.val))
    (h22 : s 22 = Data.unary N) (h23 : s 23 = Data.unary trials)
    (h24 : s 24 = tapeData tape offset finish tail) :
    ∃ out c, Exec sampleStepCode s out c ∧ c ≤ sampleStepBudget N trials ∧
      out 9 = Data.list (rankValues ((extensionStepProgram Q hn trials x).run tape offset).1.val) ∧
      out 24 = tapeData tape ((extensionStepProgram Q hn trials x).run tape offset).2 finish tail := by
  let a := (Op.copy (11 : Fin 25) 22).apply s
  obtain ⟨smallCount, cc, hc, hcc, hc7⟩ := labelCountCode_exec N (a ∘ sampleCountRegisters)
    (by simp [a, Op.apply, sampleCountRegisters, h22])
  obtain ⟨b, hb, hbp⟩ := hc.rename sampleCountRegisters sampleCountRegisters_injective a rfl
  have hb7 : b 7 = Data.unary (extensionLabelCount N) := (congrFun hbp 7).trans hc7
  have hb23 : b 23 = Data.unary trials := by simpa [a, Op.apply] using (hb.frame 23 (by decide)).trans h23
  have hb24 : b 24 = tapeData tape offset finish tail := by simpa [a, Op.apply] using (hb.frame 24 (by decide)).trans h24
  let d := (Op.copy (12 : Fin 25) 23).apply b
  let e := (Op.copy (8 : Fin 25) 24).apply d
  obtain ⟨smallRetry, cr, hr, hcr, hr10, hr8⟩ := retryCode_exec (extensionLabelCount N) trials tape offset finish tail hspace
    (e ∘ sampleRetryRegisters) (by simpa [e, d, Op.apply, sampleRetryRegisters] using hb7)
    (by simpa [e, d, Op.apply, sampleRetryRegisters] using hb24)
    (by simpa [e, d, Op.apply, sampleRetryRegisters] using hb23)
  obtain ⟨f, hf, hfp⟩ := hr.rename sampleRetryRegisters sampleRetryRegisters_injective e rfl
  have hf10 := (congrFun hfp 10).trans hr10
  have hf8 := (congrFun hfp 8).trans hr8
  let g := (Op.copy (24 : Fin 25) 8).apply f
  obtain ⟨h, hh, hh12⟩ := sampleFallbackCode_exec hn ((boundedUniformProgram (extensionLabelCount N) trials).run tape offset).1 g
    (by simpa [g, Op.apply] using hf10)
  have hh19 : h 19 = columnsData (directedColumns Q) := by
    simpa [g, e, d, a, Op.apply] using (hh.frame 19 (by decide)).trans
      ((hf.frame 19 (by decide)).trans ((hb.frame 19 (by decide)).trans h19))
  have hh20 : h 20 = Data.list (rankValues x.val) := by
    simpa [g, e, d, a, Op.apply] using (hh.frame 20 (by decide)).trans
      ((hf.frame 20 (by decide)).trans ((hb.frame 20 (by decide)).trans h20))
  have hh22 : h 22 = Data.unary N := by
    simpa [g, e, d, a, Op.apply] using (hh.frame 22 (by decide)).trans
      ((hf.frame 22 (by decide)).trans ((hb.frame 22 (by decide)).trans h22))
  have hh24 : h 24 = tapeData tape ((boundedUniformProgram (extensionLabelCount N) trials).run tape offset).2 finish tail := by
    simpa [g, Op.apply] using (hh.frame 24 (by decide)).trans hf8
  let j := (Op.copy (11 : Fin 25) 22).apply h
  obtain ⟨smallStep, cs, hs, hcs, hs9⟩ := encodedStepCode_exec Q x
    (((boundedUniformProgram (extensionLabelCount N) trials).run tape offset).1.getD (extensionFallback N hn))
    (j ∘ sampleStepRegisters) (by simpa [j, Op.apply, sampleStepRegisters] using hh19)
    (by simpa [j, Op.apply, sampleStepRegisters] using hh20)
    (by simpa [j, Op.apply, sampleStepRegisters] using hh22)
    (by simpa [j, Op.apply, sampleStepRegisters] using hh12)
  obtain ⟨out, hout, hp⟩ := hs.rename sampleStepRegisters sampleStepRegisters_injective j rfl
  refine ⟨out, cc + cr + cs + 15, ?_, by dsimp [sampleStepBudget]; omega, ?_, ?_⟩
  · have hall := Exec.seq (Exec.op (.copy 11 22) s) (Exec.seq hb
      (Exec.seq (Exec.op (.copy 12 23) b) (Exec.seq (Exec.op (.copy 8 24) d)
        (Exec.seq hf (Exec.seq (Exec.op (.copy 24 8) f) (Exec.seq hh
          (Exec.seq (Exec.op (.copy 11 22) h) hout)))))))
    convert hall using 1
    omega
  · simpa only [extensionStepProgram, BitProgram.run_map] using (congrFun hp 9).trans hs9
  · have ho := (hout.frame 24 (by decide)).trans hh24
    simpa only [extensionStepProgram, BitProgram.run_map] using ho

theorem sampleStepBudget_polynomial (N t : ℕ) : sampleStepBudget N t ≤
    t * (120 * N ^ 6 + 112 * N ^ 3 + 59) + 54 * N ^ 3 + 46 * N ^ 2 + 96 * N + 176 := by
  have hlabel := extensionLabelCount_le N
  have hsq := Nat.pow_le_pow_left hlabel 2
  have hm : t * (30 * extensionLabelCount N ^ 2 + 56 * extensionLabelCount N + 59) ≤
      t * (120 * N ^ 6 + 112 * N ^ 3 + 59) := by
    apply Nat.mul_le_mul_left
    nlinarith [show (2 * N ^ 3) ^ 2 = 4 * N ^ 6 by ring]
  simp only [sampleStepBudget, retryBudget, trialBudget, labelCountBudget, encodedStepBudget_polynomial]
  nlinarith

end GeneralizedSorting.Machine
