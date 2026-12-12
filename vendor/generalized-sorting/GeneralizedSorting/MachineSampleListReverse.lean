import GeneralizedSorting.MachineWrite
import GeneralizedSorting.MachineRename

namespace GeneralizedSorting.Machine

def sampleReverseRegisters : Fin 5 → Fin 30 := ![0, 27, 2, 26, 1]
theorem sampleReverseRegisters_injective : Function.Injective sampleReverseRegisters := by decide

/-- Reverse accumulator27 in place using cursor26 and scratch1. This is real
list traversal, with one newly allocated pair per list entry. -/
def sampleReverseCode : Code 30 := .seq (.op (.copy 26 27))
  (.seq (.op (.clear 27)) (restoreLoop.rename sampleReverseRegisters))

theorem sampleReverseCode_exec (xs : List Data) (s : Store 30)
    (h27 : s 27 = Data.list xs) :
    ∃ out, Exec sampleReverseCode s out (6 * xs.length + 5) ∧
      out 27 = Data.list xs.reverse ∧ out 26 = .nil := by
  let a := (Op.copy (26 : Fin 30) 27).apply s
  let b := (Op.clear (27 : Fin 30)).apply a
  obtain ⟨small, he, ho3, ho1, _, _⟩ := restoreLoop_exec xs [] (b ∘ sampleReverseRegisters)
    (by simp [b, a, Op.apply, sampleReverseRegisters, h27])
    (by simp [b, Op.apply, sampleReverseRegisters, Data.list])
  obtain ⟨out, hr, hp⟩ := he.rename sampleReverseRegisters sampleReverseRegisters_injective b rfl
  refine ⟨out, ?_, ?_, (congrFun hp 3).trans ho3⟩
  · have hh := Exec.seq (Exec.op (.copy 26 27) s) (Exec.seq (Exec.op (.clear 27) a) hr)
    convert hh using 1
    omega
  · simpa using (congrFun hp 1).trans ho1

end GeneralizedSorting.Machine
