import GeneralizedSorting.MachineTestDrawList
import GeneralizedSorting.MachineTestParameters

namespace GeneralizedSorting.Machine

def testListRegisters : Fin 17 → Fin 26 := Fin.castLE (by decide)
theorem testListRegisters_injective : Function.Injective testListRegisters := by decide

/-- Copy the public parameters and generated tape into the list routine. -/
def testListSetupCode : Code 26 := .seq (.op (.copy 7 19))
  (.seq (.op (.copy 8 24)) (.seq (.op (.copy 13 22))
    (.seq (.op (.copy 14 23)) (testDrawListCode.rename testListRegisters))))

theorem testListSetupCode_exec (m R : ℕ) (fallback : Fin m) (count : ℕ)
    (tape : ℕ → Fin 2) (finish : ℕ)
    (hspace : count * (Nat.clog 2 R * rejectionBits m) ≤ finish) (s : Store 26)
    (h19 : s 19 = Data.unary m) (h24 : s 24 = tapeData tape 0 finish [])
    (h22 : s 22 = Data.unary fallback.val) (h23 : s 23 = Data.unary count)
    (h15 : s 15 = Data.unary (Nat.clog 2 R)) :
    ∃ out cost, Exec testListSetupCode s out cost ∧ cost ≤ testDrawListBudget m R count + 8 ∧
      out 16 = Data.list (((RandomRAM.drawListProgram (testDrawProgram m R fallback) count).run tape 0).1.map
        (fun i => Data.unary i.val)) ∧
      out 8 = tapeData tape ((RandomRAM.drawListProgram (testDrawProgram m R fallback) count).run tape 0).2 finish [] := by
  let a := (Op.copy (7 : Fin 26) 19).apply s
  let b := (Op.copy (8 : Fin 26) 24).apply a
  let c := (Op.copy (13 : Fin 26) 22).apply b
  let d := (Op.copy (14 : Fin 26) 23).apply c
  obtain ⟨small, cost, he, hc, ho16, ho8⟩ := testDrawListCode_exec m R fallback count tape 0 finish []
    (by simpa using hspace) (d ∘ testListRegisters)
    (by simpa [d, c, b, a, Op.apply, testListRegisters] using h19)
    (by simpa [d, c, b, a, Op.apply, testListRegisters] using h24)
    (by simpa [d, c, b, a, Op.apply, testListRegisters] using h22)
    (by simpa [d, c, b, a, Op.apply, testListRegisters] using h23)
    (by simpa [d, c, b, a, Op.apply, testListRegisters] using h15)
  obtain ⟨out, hm, hp⟩ := he.rename testListRegisters testListRegisters_injective d rfl
  refine ⟨out, cost + 8, ?_, by omega, (congrFun hp 16).trans ho16, (congrFun hp 8).trans ho8⟩
  have hh := Exec.seq (Exec.op (.copy 7 19) s) (Exec.seq (Exec.op (.copy 8 24) a)
    (Exec.seq (Exec.op (.copy 13 22) b) (Exec.seq (Exec.op (.copy 14 23) c) hm)))
  convert hh using 1
  omega

end GeneralizedSorting.Machine
