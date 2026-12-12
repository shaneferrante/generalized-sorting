import GeneralizedSorting.MachinePredictionAccess
import GeneralizedSorting.MachineSignedKnowledge

namespace GeneralizedSorting.Machine

def testPredictionRegisters (i : Fin 8) : Fin 24 := i.castAdd 16

theorem testPredictionRegisters_injective : Function.Injective testPredictionRegisters := by
  intro i j hij
  apply Fin.ext
  exact congrArg (fun k : Fin 24 => k.val) hij

/-- Public endpoints13/14, dimension23 and fixed prediction matrix6; output7. -/
def testPredictionCore : Code 24 := .seq (.op (.copy 0 13)) (.seq (.op (.copy 1 23))
  (.seq (.op (.copy 2 14)) (graphAccessCode.rename testPredictionRegisters)))

theorem testPredictionCore_exec {N : ℕ} (prediction : PairPrediction N) (u v : Fin N)
    (s : Store 24) (h6 : s 6 = RandomRAM.predictionData prediction)
    (h13 : s 13 = Data.unary u.val) (h14 : s 14 = Data.unary v.val) (h23 : s 23 = Data.unary N) :
    ∃ out, Exec testPredictionCore s out (graphAccessCost N u.val v.val + 6) ∧
      out 7 = Data.bit (prediction u v) := by
  let a := (Op.copy (0 : Fin 24) 13).apply s
  let b := (Op.copy (1 : Fin 24) 23).apply a
  let c := (Op.copy (2 : Fin 24) 14).apply b
  obtain ⟨small, hs, ho⟩ := predictionAccessCode_exec prediction u v (c ∘ testPredictionRegisters)
    (by simpa [c, b, a, Op.apply, testPredictionRegisters] using h13)
    (by simpa [c, b, a, Op.apply, testPredictionRegisters] using h23)
    (by simpa [c, b, a, Op.apply, testPredictionRegisters] using h14)
    (by simpa [c, b, a, Op.apply, testPredictionRegisters] using h6)
  obtain ⟨out, he, hp⟩ := hs.rename testPredictionRegisters testPredictionRegisters_injective c rfl
  refine ⟨out, ?_, (congrFun hp 7).trans ho⟩
  have hh := Exec.seq (Exec.op (.copy 0 13) s) (Exec.seq (Exec.op (.copy 1 23) a)
    (Exec.seq (Exec.op (.copy 2 14) b) he))
  convert hh using 1
  omega

/-- Preserve the frozen prediction matrix pointer around destructive cursor
traversal. Register19 is temporary and is not an input to the graph routine. -/
def testPredictionCode : Code 24 := .seq (.op (.copy 19 6))
  (.seq testPredictionCore (.op (.copy 6 19)))

theorem testPredictionCode_exec {N : ℕ} (prediction : PairPrediction N) (u v : Fin N)
    (s : Store 24) (h6 : s 6 = RandomRAM.predictionData prediction)
    (h13 : s 13 = Data.unary u.val) (h14 : s 14 = Data.unary v.val) (h23 : s 23 = Data.unary N) :
    ∃ out, Exec testPredictionCode s out (graphAccessCost N u.val v.val + 10) ∧
      out 7 = Data.bit (prediction u v) ∧ out 6 = s 6 := by
  let a := (Op.copy (19 : Fin 24) 6).apply s
  obtain ⟨b, hb, hb7⟩ := testPredictionCore_exec prediction u v a
    (by simpa [a, Op.apply] using h6) (by simpa [a, Op.apply] using h13)
    (by simpa [a, Op.apply] using h14) (by simpa [a, Op.apply] using h23)
  let out := (Op.copy (6 : Fin 24) 19).apply b
  refine ⟨out, ?_, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 19 6) s) (Exec.seq hb (Exec.op (.copy 6 19) b))
    convert hh using 1
    omega
  · simpa [out, Op.apply] using hb7
  · have hh := hb.frame 19 (by decide)
    simpa [out, a, Op.apply] using hh

def testTrueCode : Code 24 := .seq (.op (.clear 7)) (.op (.pair 7 7 7))

theorem testTrueCode_exec (s : Store 24) :
    ∃ out, Exec testTrueCode s out 3 ∧ out 7 = Data.bit true := by
  let mid := (Op.clear (7 : Fin 24)).apply s
  let out := (Op.pair (7 : Fin 24) 7 7).apply mid
  exact ⟨out, Exec.seq (Exec.op (.clear 7) s) (Exec.op (.pair 7 7 7) mid), rfl⟩

/-- Compare the actual answer18 to the stored prediction7. Output7 is true
exactly on disagreement. -/
def testDisagreementCode : Code 24 := .branch 18 .skip
  (.branch 7 testTrueCode (.op (.clear 7)))

theorem testDisagreementCode_exec (answer prediction : Bool) (s : Store 24)
    (h18 : s 18 = Data.bit answer) (h7 : s 7 = Data.bit prediction) :
    ∃ out cost, Exec testDisagreementCode s out cost ∧
      out 7 = Data.bit (decide (answer ≠ prediction)) ∧ cost ≤ 5 := by
  cases answer with
  | false =>
    refine ⟨s, 2, Exec.branch_nil h18 (Exec.skip s), ?_, by omega⟩
    cases prediction <;> simpa [Data.bit] using h7
  | true =>
    cases prediction with
    | false =>
      obtain ⟨out, he, ho⟩ := testTrueCode_exec s
      exact ⟨out, 5, Exec.branch_pair h18 (Exec.branch_nil h7 he), ho, le_rfl⟩
    | true =>
      let out := (Op.clear (7 : Fin 24)).apply s
      exact ⟨out, 3, Exec.branch_pair h18 (Exec.branch_pair h7 (Exec.op (.clear 7) s)), rfl, by omega⟩

end GeneralizedSorting.Machine
