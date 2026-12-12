import GeneralizedSorting.MachineFullMask
import GeneralizedSorting.MachineRankInverse

namespace GeneralizedSorting.Machine

def initial26Registers : Fin 18 → Fin 26 := Fin.castLE (by decide)
theorem initial26Registers_injective : Function.Injective initial26Registers := by decide

def publicInitialRankCode : Code 26 := .seq fullMaskCode
  (.seq (.op (.copy 11 19)) (.seq (.op (.copy 13 22))
    (.seq (initialOrderCode.rename initial26Registers) (.op (.copy 20 14)))))

def publicInitialRankBudget (N : ℕ) : ℕ := initialOrderBudget N + 4 * N + 16

theorem publicInitialRankCode_exec {N : ℕ} (Q : Finset (Fin N × Fin N))
    (h : Nonempty (Extension Q)) (s : Store 26)
    (h19 : s 19 = columnsData (directedColumns Q)) (h22 : s 22 = Data.unary N) :
    ∃ out c, Exec publicInitialRankCode s out c ∧ c ≤ publicInitialRankBudget N ∧
      out 20 = Data.list (rankValues (initialExtension Q h).val) := by
  obtain ⟨a, ha, ha12⟩ := fullMaskCode_exec N s h22
  let b := (Op.copy (11 : Fin 26) 19).apply a
  let d := (Op.copy (13 : Fin 26) 22).apply b
  obtain ⟨small, ci, hi, hci, hi14⟩ := initialOrderCode_exec Q (d ∘ initial26Registers)
    (by simpa [d, b, Op.apply, initial26Registers] using (ha.frame 19 (by decide)).trans h19)
    (by simpa [d, b, Op.apply, initial26Registers, remainingBits_univ_data] using ha12)
    (by simpa [d, b, Op.apply, initial26Registers] using (ha.frame 22 (by decide)).trans h22)
  obtain ⟨mid, hm, hp⟩ := hi.rename initial26Registers initial26Registers_injective d rfl
  let out := (Op.copy (20 : Fin 26) 14).apply mid
  refine ⟨out, (4 * N + 9) + ci + 7, ?_, ?_, ?_⟩
  · have he := Exec.seq ha (Exec.seq (Exec.op (.copy 11 19) a)
      (Exec.seq (Exec.op (.copy 13 22) b) (Exec.seq hm (Exec.op (.copy 20 14) mid))))
    convert he using 1
    omega
  · dsimp [publicInitialRankBudget]
    omega
  · have hh := (congrFun hp 14).trans hi14
    change mid 14 = _
    simpa only [initial26Registers, fillRanks_topoList Q h, rankValues, initialExtension] using hh

end GeneralizedSorting.Machine
