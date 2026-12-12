import GeneralizedSorting.MachineBoundaryBuild
import GeneralizedSorting.MachineListLength

namespace GeneralizedSorting.Machine

def labelCountRegisters : Fin 3 → Fin 12 := ![0, 7, 2]
theorem labelCountRegisters_injective : Function.Injective labelCountRegisters := by decide

def labelCountCode : Code 12 := .seq boundaryTableCode (.seq (.op (.copy 0 6))
  (.seq (lengthCode.rename labelCountRegisters) (.seq (.op (.copy 0 7)) (addCode.rename labelCountRegisters))))
def labelCountBudget (N : ℕ) : ℕ := 22 * N ^ 3 + 16 * N ^ 2 + 16 * N + 27

theorem labelCountCode_exec (N : ℕ) (s : Store 12) (h11 : s 11 = Data.unary N) :
    ∃ out c, Exec labelCountCode s out c ∧ c ≤ labelCountBudget N ∧
      out 7 = Data.unary (extensionLabelCount N) := by
  obtain ⟨a, c, ha, hc, ha6⟩ := boundaryTableCode_exec N s h11
  let b := (Op.copy (0 : Fin 12) 6).apply a
  obtain ⟨small, he, ho7, _⟩ := lengthCode_exec (boundaryTable N) (b ∘ labelCountRegisters)
    (by simpa [b, Op.apply, labelCountRegisters] using ha6)
  obtain ⟨d, hd, hdp⟩ := he.rename labelCountRegisters labelCountRegisters_injective b rfl
  have hd7 : d 7 = Data.unary (chainMass N) := by
    simpa only [boundaryTable_length] using (congrFun hdp 1).trans ho7
  let e := (Op.copy (0 : Fin 12) 7).apply d
  obtain ⟨smallOut, hadd, _, hadd7⟩ := addCode_exec (chainMass N) (chainMass N) (e ∘ labelCountRegisters)
    (by simpa [e, Op.apply, labelCountRegisters] using hd7)
    (by simpa [e, Op.apply, labelCountRegisters] using hd7)
  obtain ⟨out, hout, hp⟩ := hadd.rename labelCountRegisters labelCountRegisters_injective e rfl
  refine ⟨out, c + 8 * chainMass N + 14, ?_, ?_, ?_⟩
  · have hh := Exec.seq ha (Exec.seq (Exec.op (.copy 0 6) a)
      (Exec.seq hd (Exec.seq (Exec.op (.copy 0 7) d) hout)))
    convert hh using 1
    rw [boundaryTable_length]
    omega
  · have hmass := chainMass_le_cube N
    dsimp [labelCountBudget, boundaryTableBudget] at *
    omega
  · simpa [extensionLabelCount, mul_two] using (congrFun hp 1).trans hadd7

end GeneralizedSorting.Machine
