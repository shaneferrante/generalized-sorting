import GeneralizedSorting.MachineSampleStep
import GeneralizedSorting.BitWalkRun

namespace GeneralizedSorting.Machine

set_option maxRecDepth 4000

def sampleWalkBody : Code 26 := .seq (sampleStepCode.rename Fin.castSucc)
  (.seq (.op (.copy 20 9)) (.op (.right 25 25)))

theorem sampleWalkBody_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (x : Extension Q)
    (hn : 2 ≤ N) (trials t : ℕ) (tape : ℕ → Fin 2) (offset finish : ℕ) (tail : List Data)
    (hspace : offset + trials * rejectionBits (extensionLabelCount N) ≤ finish) (s : Store 26)
    (h19 : s 19 = columnsData (directedColumns Q)) (h20 : s 20 = Data.list (rankValues x.val))
    (h22 : s 22 = Data.unary N) (h23 : s 23 = Data.unary trials)
    (h24 : s 24 = tapeData tape offset finish tail) (h25 : s 25 = Data.unary (t + 1)) :
    ∃ out c, Exec sampleWalkBody s out c ∧ c ≤ sampleStepBudget N trials + 4 ∧
      out 20 = Data.list (rankValues ((extensionStepProgram Q hn trials x).run tape offset).1.val) ∧
      out 24 = tapeData tape ((extensionStepProgram Q hn trials x).run tape offset).2 finish tail ∧
      out 25 = Data.unary t := by
  obtain ⟨small, c, he, hc, ho9, ho24⟩ := sampleStepCode_exec Q x hn trials tape offset finish tail hspace
    (s ∘ Fin.castSucc) h19 h20 h22 h23 h24
  obtain ⟨mid, hm, hp⟩ := he.rename Fin.castSucc (Fin.castSucc_injective 25) s rfl
  have hm9 := (congrFun hp 9).trans ho9
  have hm24 := (congrFun hp 24).trans ho24
  have hm25 := (hm.frame 25 (by decide)).trans h25
  let a := (Op.copy (20 : Fin 26) 9).apply mid
  let out := (Op.right (25 : Fin 26) 25).apply a
  refine ⟨out, c + 4, ?_, by omega, ?_, ?_, ?_⟩
  · have hh := Exec.seq hm (Exec.seq (Exec.op (.copy 20 9) mid) (Exec.op (.right 25 25) a))
    convert hh using 1
    omega
  · simpa [out, a, Op.apply] using hm9
  · simpa [out, a, Op.apply] using hm24
  · simp [out, a, Op.apply, hm25, Data.unary, Data.right]

def sampleWalkLoop : Code 26 := .loop 25 sampleWalkBody

theorem sampleWalkLoop_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (x : Extension Q)
    (hn : 2 ≤ N) (trials steps : ℕ) (tape : ℕ → Fin 2) (offset finish : ℕ) (tail : List Data)
    (hspace : offset + steps * (trials * rejectionBits (extensionLabelCount N)) ≤ finish) (s : Store 26)
    (h19 : s 19 = columnsData (directedColumns Q)) (h20 : s 20 = Data.list (rankValues x.val))
    (h22 : s 22 = Data.unary N) (h23 : s 23 = Data.unary trials)
    (h24 : s 24 = tapeData tape offset finish tail) (h25 : s 25 = Data.unary steps) :
    ∃ out c, Exec sampleWalkLoop s out c ∧ c ≤ steps * (sampleStepBudget N trials + 5) + 1 ∧
      out 20 = Data.list (rankValues ((extensionWalkProgram Q hn trials steps x).run tape offset).1.val) ∧
      out 24 = tapeData tape ((extensionWalkProgram Q hn trials steps x).run tape offset).2 finish tail := by
  induction steps generalizing x offset s with
  | zero => exact ⟨s, 1, Exec.loop_nil h25, by simp, h20, h24⟩
  | succ steps ih =>
    simp only [Nat.add_mul, Nat.one_mul] at hspace
    have hfirst : offset + trials * rejectionBits (extensionLabelCount N) ≤ finish := by omega
    obtain ⟨mid, cb, hb, hcb, hm20, hm24, hm25⟩ := sampleWalkBody_exec Q x hn trials steps tape offset finish tail
      hfirst s h19 h20 h22 h23 h24 h25
    have hbnext := (extensionStepProgram_offset_bounds Q hn trials x tape offset).2
    obtain ⟨out, c, he, hc, ho20, ho24⟩ := ih ((extensionStepProgram Q hn trials x).run tape offset).1
      ((extensionStepProgram Q hn trials x).run tape offset).2 (by omega) mid
      ((hb.frame 19 (by decide)).trans h19) hm20 ((hb.frame 22 (by decide)).trans h22)
      ((hb.frame 23 (by decide)).trans h23) hm24 hm25
    refine ⟨out, 1 + cb + c, Exec.loop_pair h25 hb he, by nlinarith, ?_, ?_⟩
    · simpa only [extensionWalkProgram_run_succ] using ho20
    · simpa only [extensionWalkProgram_run_succ] using ho24

def sampleWalkCode : Code 26 := .seq sampleWalkLoop (.op (.copy 9 20))
def sampleWalkBudget (N trials steps : ℕ) : ℕ := steps * (sampleStepBudget N trials + 5) + 3

theorem sampleWalkCode_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (x : Extension Q)
    (hn : 2 ≤ N) (trials steps : ℕ) (tape : ℕ → Fin 2) (offset finish : ℕ) (tail : List Data)
    (hspace : offset + steps * (trials * rejectionBits (extensionLabelCount N)) ≤ finish) (s : Store 26)
    (h19 : s 19 = columnsData (directedColumns Q)) (h20 : s 20 = Data.list (rankValues x.val))
    (h22 : s 22 = Data.unary N) (h23 : s 23 = Data.unary trials)
    (h24 : s 24 = tapeData tape offset finish tail) (h25 : s 25 = Data.unary steps) :
    ∃ out c, Exec sampleWalkCode s out c ∧ c ≤ sampleWalkBudget N trials steps ∧
      out 9 = Data.list (rankValues ((extensionWalkProgram Q hn trials steps x).run tape offset).1.val) ∧
      out 24 = tapeData tape ((extensionWalkProgram Q hn trials steps x).run tape offset).2 finish tail := by
  obtain ⟨mid, c, he, hc, hm20, hm24⟩ := sampleWalkLoop_exec Q x hn trials steps tape offset finish tail hspace
    s h19 h20 h22 h23 h24 h25
  let out := (Op.copy (9 : Fin 26) 20).apply mid
  refine ⟨out, c + 2, ?_, by dsimp [sampleWalkBudget]; omega, ?_, ?_⟩
  · have hh := Exec.seq he (Exec.op (.copy 9 20) mid)
    convert hh using 1
    omega
  · simpa [out, Op.apply] using hm20
  · simpa [out, Op.apply] using hm24

theorem sampleWalkBudget_polynomial (N trials steps : ℕ) : sampleWalkBudget N trials steps ≤
    steps * (trials * (120 * N ^ 6 + 112 * N ^ 3 + 59) +
      54 * N ^ 3 + 46 * N ^ 2 + 96 * N + 181) + 3 := by
  have hh := Nat.mul_le_mul_left steps (sampleStepBudget_polynomial N trials)
  dsimp [sampleWalkBudget]
  nlinarith

end GeneralizedSorting.Machine
