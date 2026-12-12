import GeneralizedSorting.MachineBinaryRead
import GeneralizedSorting.MachineClog

namespace GeneralizedSorting.Machine

def trialClogRegisters : Fin 8 → Fin 12 := Fin.castLE (by decide)
def trialReadRegisters : Fin 7 → Fin 12 := Fin.castLE (by decide)
theorem trialClogRegisters_injective : Function.Injective trialClogRegisters := by decide
theorem trialReadRegisters_injective : Function.Injective trialReadRegisters := by decide

/-- m7 and tape8 are inputs. The bit count is computed, then the prefix is read. -/
def trialReadCode : Code 12 := .seq (clogCode.rename trialClogRegisters)
  (.seq (.op (.copy 5 4)) (.seq (.op (.copy 4 8)) (binaryReadCode.rename trialReadRegisters)))

theorem trialReadCode_exec (m : ℕ) (digits : Fin (rejectionBits m) → Fin 2)
    (tail : List Data) (s : Store 12) (h7 : s 7 = Data.unary m)
    (h8 : s 8 = Data.list ((List.ofFn digits).map (fun b => Data.unary b.val) ++ tail)) :
    ∃ out c, Exec trialReadCode s out c ∧ c ≤ 30 * m ^ 2 + 46 * m + 35 ∧
      out 1 = Data.unary (binaryValue digits).val ∧ out 4 = Data.list tail := by
  obtain ⟨small, cc, he, hc, _, ho4⟩ := clogCode_exec m (s ∘ trialClogRegisters) h7
  obtain ⟨a, ha, hap⟩ := he.rename trialClogRegisters trialClogRegisters_injective s rfl
  have ha4 : a 4 = Data.unary (rejectionBits m) := (congrFun hap 4).trans ho4
  have ha8 := (ha.frame 8 (by decide)).trans h8
  let b := (Op.copy (5 : Fin 12) 4).apply a
  let d := (Op.copy (4 : Fin 12) 8).apply b
  obtain ⟨smallRead, cr, hr, hcr, hr1, hr4⟩ := binaryReadCode_trial_all m digits tail (d ∘ trialReadRegisters)
    (by simpa [d, b, Op.apply, trialReadRegisters] using ha8)
    (by simpa [d, b, Op.apply, trialReadRegisters] using ha4)
  obtain ⟨out, hout, hp⟩ := hr.rename trialReadRegisters trialReadRegisters_injective d rfl
  refine ⟨out, cc + cr + 5, ?_, by omega, (congrFun hp 1).trans hr1, (congrFun hp 4).trans hr4⟩
  have hh := Exec.seq ha (Exec.seq (Exec.op (.copy 5 4) a) (Exec.seq (Exec.op (.copy 4 8) b) hout))
  convert hh using 1
  omega

end GeneralizedSorting.Machine
