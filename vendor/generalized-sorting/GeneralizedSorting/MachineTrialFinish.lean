import GeneralizedSorting.MachineTrialRead
import GeneralizedSorting.MachineSourceScan

namespace GeneralizedSorting.Machine

def trialCompareRegisters : Fin 4 → Fin 12 := Fin.castLE (by decide)
theorem trialCompareRegisters_injective : Function.Injective trialCompareRegisters := by decide

def trialResultCode : Code 12 := .branch 2 (.op (.clear 10)) (.op (.pair 10 9 11))
theorem trialResultCode_exec (a m : ℕ) (s : Store 12)
    (h2 : s 2 = Data.bit (decide (a < m))) (h9 : s 9 = Data.unary a) (h11 : s 11 = .nil) :
    ∃ out, Exec trialResultCode s out 2 ∧
      out 10 = Data.optionUnary (if a < m then some a else none) := by
  by_cases h : a < m
  · refine ⟨(Op.pair (10 : Fin 12) 9 11).apply s,
      Exec.branch_pair (by simpa [h, Data.bit] using h2) (Exec.op _ _), ?_⟩
    simp [Op.apply, h9, h11, h, Data.optionUnary]
  · refine ⟨(Op.clear (10 : Fin 12)).apply s,
      Exec.branch_nil (by simpa [h, Data.bit] using h2) (Exec.op _ _), ?_⟩
    simp [Op.apply, h, Data.optionUnary]

def trialFinishCode : Code 12 := .seq (.op (.copy 9 1)) (.seq (.op (.copy 8 4))
  (.seq (.op (.copy 0 9)) (.seq (.op (.copy 1 7))
    (.seq (compareCode.rename trialCompareRegisters) (.seq (.op (.clear 11)) trialResultCode)))))

theorem trialFinishCode_exec (a m : ℕ) (tail : List Data) (s : Store 12)
    (h1 : s 1 = Data.unary a) (h4 : s 4 = Data.list tail) (h7 : s 7 = Data.unary m) :
    ∃ out c, Exec trialFinishCode s out c ∧ c ≤ 5 * a + 19 ∧
      out 10 = Data.optionUnary (if a < m then some a else none) ∧ out 8 = Data.list tail := by
  let b := (Op.copy (9 : Fin 12) 1).apply s
  let d := (Op.copy (8 : Fin 12) 4).apply b
  let e := (Op.copy (0 : Fin 12) 9).apply d
  let f := (Op.copy (1 : Fin 12) 7).apply e
  obtain ⟨small, c, he, hc, hs2, _⟩ := compareCode_exec a m (f ∘ trialCompareRegisters)
    (by simp [f, e, d, b, Op.apply, trialCompareRegisters, h1])
    (by simp [f, e, d, b, Op.apply, trialCompareRegisters, h7])
  obtain ⟨mid, hm, hp⟩ := he.rename trialCompareRegisters trialCompareRegisters_injective f rfl
  have hm2 : mid 2 = Data.bit (decide (a < m)) := (congrFun hp 2).trans hs2
  have hm9 : mid 9 = Data.unary a := by simpa [f, e, d, b, Op.apply] using (hm.frame 9 (by decide)).trans h1
  have hm8 : mid 8 = Data.list tail := by simpa [f, e, d, b, Op.apply] using (hm.frame 8 (by decide)).trans h4
  let g := (Op.clear (11 : Fin 12)).apply mid
  obtain ⟨out, ho, ho10⟩ := trialResultCode_exec a m g
    (by simpa [g, Op.apply] using hm2) (by simpa [g, Op.apply] using hm9) (by simp [g, Op.apply])
  refine ⟨out, c + 13, ?_, by omega, ho10, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 9 1) s) (Exec.seq (Exec.op (.copy 8 4) b)
      (Exec.seq (Exec.op (.copy 0 9) d) (Exec.seq (Exec.op (.copy 1 7) e)
        (Exec.seq hm (Exec.seq (Exec.op (.clear 11) mid) ho)))))
    convert hh using 1
    omega
  · simpa [g, Op.apply] using (ho.frame 8 (by decide)).trans hm8

end GeneralizedSorting.Machine
