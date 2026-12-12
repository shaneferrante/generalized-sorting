import GeneralizedSorting.MachineTrialTape

namespace GeneralizedSorting.Machine

def retryBody : Code 13 := .seq (trialCode.rename Fin.castSucc)
  (.branch 10 (.op (.right 12 12)) (.op (.clear 12)))

theorem retryBody_exec (m : ℕ) (tape : ℕ → Fin 2) (offset finish t : ℕ) (tail : List Data)
    (hspace : offset + rejectionBits m ≤ finish) (s : Store 13)
    (h7 : s 7 = Data.unary m) (h8 : s 8 = tapeData tape offset finish tail)
    (h12 : s 12 = Data.unary (t + 1)) :
    ∃ out c, Exec retryBody s out c ∧ c ≤ trialBudget m + 3 ∧
      out 10 = Data.optionUnary (((trialProgram m).run tape offset).1.map Fin.val) ∧
      out 8 = tapeData tape ((trialProgram m).run tape offset).2 finish tail ∧
      out 12 = if ((trialProgram m).run tape offset).1 = none then Data.unary t else .nil := by
  obtain ⟨small, c, he, hc, ho10, ho8⟩ := trialCode_tape m tape offset finish tail hspace
    (s ∘ Fin.castSucc) h7 h8
  obtain ⟨mid, hm, hp⟩ := he.rename Fin.castSucc (Fin.castSucc_injective 12) s rfl
  have hm10 : mid 10 = Data.optionUnary (((trialProgram m).run tape offset).1.map Fin.val) := (congrFun hp 10).trans ho10
  have hm8 := (congrFun hp 8).trans ho8
  have hm12 := (hm.frame 12 (by decide)).trans h12
  cases hv : ((trialProgram m).run tape offset).1 with
  | none =>
    let out := (Op.right (12 : Fin 13) 12).apply mid
    refine ⟨out, c + 3, ?_, by omega, ?_, ?_, ?_⟩
    · have hh := Exec.seq hm (Exec.branch_nil (b := .op (.clear 12))
        (by simpa [hv, Data.optionUnary] using hm10) (Exec.op (.right 12 12) mid))
      convert hh using 1
      omega
    · simpa [out, Op.apply, hv] using hm10
    · simpa [out, Op.apply] using hm8
    · simp [out, Op.apply, hm12, Data.unary, Data.right]
  | some value =>
    let out := (Op.clear (12 : Fin 13)).apply mid
    refine ⟨out, c + 3, ?_, by omega, ?_, ?_, ?_⟩
    · have hh := Exec.seq hm (Exec.branch_pair (a := .op (.right 12 12))
        (by simpa [hv, Data.optionUnary] using hm10) (Exec.op (.clear 12) mid))
      convert hh using 1
      omega
    · simpa [out, Op.apply, hv] using hm10
    · simpa [out, Op.apply] using hm8
    · simp [out, Op.apply]

def retryLoop : Code 13 := .loop 12 retryBody

theorem retryLoop_exec (m t : ℕ) (tape : ℕ → Fin 2) (offset finish : ℕ) (tail : List Data)
    (hspace : offset + t * rejectionBits m ≤ finish) (s : Store 13)
    (h7 : s 7 = Data.unary m) (h8 : s 8 = tapeData tape offset finish tail)
    (h10 : s 10 = .nil) (h12 : s 12 = Data.unary t) :
    ∃ out c, Exec retryLoop s out c ∧ c ≤ t * (trialBudget m + 4) + 1 ∧
      out 10 = Data.optionUnary ((retryTape m t tape offset).1.map Fin.val) ∧
      out 8 = tapeData tape (retryTape m t tape offset).2 finish tail := by
  induction t generalizing offset s with
  | zero => exact ⟨s, 1, Exec.loop_nil h12, by simp, h10, h8⟩
  | succ t ih =>
    have hfirst : offset + rejectionBits m ≤ finish := by nlinarith
    obtain ⟨mid, cb, hb, hcb, hm10, hm8, hm12⟩ := retryBody_exec m tape offset finish t tail hfirst s h7 h8 h12
    let value := acceptBelow m (binaryValue (fun i : Fin (rejectionBits m) => tape (offset + i.val)))
    have hv : ((trialProgram m).run tape offset).1 = value := by rw [trialProgram_run]
    have hoff : ((trialProgram m).run tape offset).2 = offset + rejectionBits m := by rw [trialProgram_run]
    cases hval : value with
    | none =>
      have hval' : acceptBelow m (binaryValue (fun i : Fin (rejectionBits m) => tape (offset + i.val))) = none := hval
      obtain ⟨out, c, he, hc, ho10, ho8⟩ := ih (offset + rejectionBits m)
        (by nlinarith) mid ((hb.frame 7 (by decide)).trans h7)
        (by simpa only [hoff] using hm8) (by simpa [hv, hval, Data.optionUnary] using hm10)
        (by simpa [hv, hval] using hm12)
      refine ⟨out, 1 + cb + c, Exec.loop_pair h12 hb he, ?_, ?_, ?_⟩
      · nlinarith
      · simpa only [retryTape, hval'] using ho10
      · simpa only [retryTape, hval'] using ho8
    | some result =>
      have hval' : acceptBelow m (binaryValue (fun i : Fin (rejectionBits m) => tape (offset + i.val))) = some result := hval
      have hz : mid 12 = .nil := by simpa [hv, hval] using hm12
      refine ⟨mid, cb + 2, ?_, ?_, ?_, ?_⟩
      · have he := Exec.loop_pair (body := retryBody) h12 hb (Exec.loop_nil hz)
        convert he using 1
        omega
      · nlinarith
      · simpa only [retryTape, hval', hv, hval] using hm10
      · simpa only [retryTape, hval', hoff] using hm8

def retryCode : Code 13 := .seq (.op (.clear 10)) retryLoop
def retryBudget (m t : ℕ) : ℕ := t * (trialBudget m + 4) + 3

/-- Exact boundedUniformProgram result and consumed prefix, on every tape. -/
theorem retryCode_exec (m t : ℕ) (tape : ℕ → Fin 2) (offset finish : ℕ) (tail : List Data)
    (hspace : offset + t * rejectionBits m ≤ finish) (s : Store 13)
    (h7 : s 7 = Data.unary m) (h8 : s 8 = tapeData tape offset finish tail)
    (h12 : s 12 = Data.unary t) :
    ∃ out c, Exec retryCode s out c ∧ c ≤ retryBudget m t ∧
      out 10 = Data.optionUnary (((boundedUniformProgram m t).run tape offset).1.map Fin.val) ∧
      out 8 = tapeData tape ((boundedUniformProgram m t).run tape offset).2 finish tail := by
  let a := (Op.clear (10 : Fin 13)).apply s
  obtain ⟨out, c, he, hc, ho10, ho8⟩ := retryLoop_exec m t tape offset finish tail hspace a
    (by simpa [a, Op.apply] using h7) (by simpa [a, Op.apply] using h8)
    (by simp [a, Op.apply]) (by simpa [a, Op.apply] using h12)
  refine ⟨out, c + 2, ?_, by dsimp [retryBudget]; omega,
    by simpa only [retryTape_eq_run] using ho10, by simpa only [retryTape_eq_run] using ho8⟩
  have hh := Exec.seq (Exec.op (.clear 10) s) he
  convert hh using 1
  omega

end GeneralizedSorting.Machine
