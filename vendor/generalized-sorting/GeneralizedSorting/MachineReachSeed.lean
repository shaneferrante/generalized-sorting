import GeneralizedSorting.MachineReachStep
import GeneralizedSorting.MachineRankTable
import GeneralizedSorting.MachineLookup

namespace GeneralizedSorting.Machine

theorem remainingBits_empty {N : ℕ} : remainingBits (∅ : Finset (Fin N)) = List.replicate N false := by
  simp [remainingBits]

theorem remainingBits_singleton {N : ℕ} (u : Fin N) :
    remainingBits ({u} : Finset (Fin N)) = (List.replicate N false).set u.val true := by
  apply List.ext_getElem
  · simp [remainingBits_length]
  · intro i hi hj
    simp only [remainingBits_length] at hi
    simp [remainingBits, List.getElem_set, Fin.ext_iff, eq_comm]

theorem remainingBits_lookup {N : ℕ} (A : Finset (Fin N)) (u : Fin N) :
    (((remainingBits A).map Data.bit)[u.val]?).getD .nil = Data.bit (decide (u ∈ A)) := by
  have hu : u.val < ((remainingBits A).map Data.bit).length := by simp [remainingBits_length]
  rw [List.getElem?_eq_getElem hu]
  simp [remainingBits]

def reachInitializeRegisters : Fin 8 → Fin 18 := ![0, 14, 1, 2, 10, 3, 4, 15]
def reachLookupRegisters : Fin 3 → Fin 18 := ![0, 1, 2]
def reachWriteRegisters : Fin 5 → Fin 18 := ![0, 14, 11, 3, 4]
theorem reachInitializeRegisters_injective : Function.Injective reachInitializeRegisters := by decide
theorem reachLookupRegisters_injective : Function.Injective reachLookupRegisters := by decide
theorem reachWriteRegisters_injective : Function.Injective reachWriteRegisters := by decide

/-- Inputs A13,u16,N17; seed output14. Q12 is preserved. -/
def reachInitialize : Code 18 := .seq (.op (.clear 14)) (.seq (.op (.clear 10))
  (.seq (.op (.copy 15 17)) (rankInitializeLoop.rename reachInitializeRegisters)))
def reachSeedLookup : Code 18 := .seq (.op (.copy 0 16))
  (.seq (.op (.copy 1 13)) (lookupCode.rename reachLookupRegisters))
def reachSeedAccept : Code 18 := .seq (.op (.copy 0 16))
  (.seq (.op (.pair 11 10 10)) (writeCode.rename reachWriteRegisters))
def reachSeedCode : Code 18 := .seq reachInitialize
  (.seq reachSeedLookup (.branch 2 .skip reachSeedAccept))

theorem reachInitialize_exec (N : ℕ) (s : Store 18) (h17 : s 17 = Data.unary N) :
    ∃ out, Exec reachInitialize s out (4 * N + 7) ∧
      out 14 = Data.list (List.replicate N Data.nil) ∧ out 10 = .nil := by
  let a := (Op.clear (14 : Fin 18)).apply s
  let b := (Op.clear (10 : Fin 18)).apply a
  let d := (Op.copy (15 : Fin 18) 17).apply b
  obtain ⟨small, he, ho⟩ := rankInitializeLoop_exec N [] (d ∘ reachInitializeRegisters)
    (by simpa [d, b, a, Op.apply, reachInitializeRegisters] using h17)
    (by simp [d, b, a, Op.apply, reachInitializeRegisters, Data.list])
    (by simp [d, b, a, Op.apply, reachInitializeRegisters])
  obtain ⟨out, hout, hp⟩ := he.rename reachInitializeRegisters reachInitializeRegisters_injective d rfl
  refine ⟨out, ?_, by simpa using (congrFun hp 1).trans ho, ?_⟩
  · have hh := Exec.seq (Exec.op (.clear 14) s) (Exec.seq (Exec.op (.clear 10) a)
      (Exec.seq (Exec.op (.copy 15 17) b) hout))
    convert hh using 1
    omega
  · simpa [d, b, a, Op.apply] using hout.frame 10 (by decide)

theorem reachSeedLookup_exec {N : ℕ} (A : Finset (Fin N)) (u : Fin N) (s : Store 18)
    (h13 : s 13 = Data.list ((remainingBits A).map Data.bit)) (h16 : s 16 = Data.unary u.val) :
    ∃ out, Exec reachSeedLookup s out (4 * u.val + 7) ∧ out 2 = Data.bit (decide (u ∈ A)) := by
  let a := (Op.copy (0 : Fin 18) 16).apply s
  let b := (Op.copy (1 : Fin 18) 13).apply a
  obtain ⟨small, he, ho, _, _⟩ := lookupCode_exec u.val ((remainingBits A).map Data.bit)
    (b ∘ reachLookupRegisters) (by simpa [b, a, Op.apply, reachLookupRegisters] using h16)
    (by simpa [b, a, Op.apply, reachLookupRegisters] using h13)
  obtain ⟨out, hout, hp⟩ := he.rename reachLookupRegisters reachLookupRegisters_injective b rfl
  refine ⟨out, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 0 16) s) (Exec.seq (Exec.op (.copy 1 13) a) hout)
    convert hh using 1
    omega
  · simpa only [remainingBits_lookup] using (congrFun hp 2).trans ho

theorem reachSeedAccept_exec {N : ℕ} (u : Fin N) (s : Store 18)
    (h14 : s 14 = Data.list (List.replicate N Data.nil)) (h16 : s 16 = Data.unary u.val) (h10 : s 10 = .nil) :
    ∃ out, Exec reachSeedAccept s out (14 * u.val + 13) ∧
      out 14 = Data.list ((remainingBits ({u} : Finset (Fin N))).map Data.bit) := by
  let a := (Op.copy (0 : Fin 18) 16).apply s
  let b := (Op.pair (11 : Fin 18) 10 10).apply a
  obtain ⟨small, he, ho⟩ := writeCode_set_exec u.val (List.replicate N Data.nil) (Data.bit true)
    (b ∘ reachWriteRegisters) (by simp)
    (by simpa [b, a, Op.apply, reachWriteRegisters] using h16)
    (by simpa [b, a, Op.apply, reachWriteRegisters] using h14)
    (by simp [b, a, Op.apply, reachWriteRegisters, h10, Data.bit])
  obtain ⟨out, hout, hp⟩ := he.rename reachWriteRegisters reachWriteRegisters_injective b rfl
  refine ⟨out, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 0 16) s) (Exec.seq (Exec.op (.pair 11 10 10) a) hout)
    convert hh using 1
    omega
  · simpa [remainingBits_singleton, List.map_set, Data.bit] using (congrFun hp 1).trans ho

theorem reachSeedCode_correct {N : ℕ} (A : Finset (Fin N)) (u : Fin N) (s : Store 18)
    (h13 : s 13 = Data.list ((remainingBits A).map Data.bit))
    (h16 : s 16 = Data.unary u.val) (h17 : s 17 = Data.unary N) :
    ∃ out c, Exec reachSeedCode s out c ∧ c ≤ 22 * N + 30 ∧
      out 14 = Data.list ((remainingBits (if u ∈ A then {u} else ∅)).map Data.bit) := by
  obtain ⟨mid, hm, hm14, hm10⟩ := reachInitialize_exec N s h17
  have hm13 := (hm.frame 13 (by decide)).trans h13
  have hm16 := (hm.frame 16 (by decide)).trans h16
  obtain ⟨next, hn, hn2⟩ := reachSeedLookup_exec A u mid hm13 hm16
  have hn14 := (hn.frame 14 (by decide)).trans hm14
  have hn10 := (hn.frame 10 (by decide)).trans hm10
  have hn16 := (hn.frame 16 (by decide)).trans hm16
  by_cases hu : u ∈ A
  · obtain ⟨out, ho, ho14⟩ := reachSeedAccept_exec u next hn14 hn16 hn10
    refine ⟨out, 4 * N + 18 * u.val + 30, ?_, ?_, by simpa [hu] using ho14⟩
    · have hh := Exec.seq hm (Exec.seq hn (Exec.branch_pair (a := .skip)
        (by simpa [hu, Data.bit] using hn2) ho))
      convert hh using 1
      omega
    · have hh := u.isLt
      omega
  · refine ⟨next, 4 * N + 4 * u.val + 18, ?_, ?_, ?_⟩
    · have hh := Exec.seq hm (Exec.seq hn (Exec.branch_nil (b := reachSeedAccept)
        (by simpa [hu, Data.bit] using hn2) (Exec.skip _)))
      convert hh using 1
      omega
    · have hh := u.isLt
      omega
    · simpa [hu, remainingBits_empty, Data.bit] using hn14

end GeneralizedSorting.Machine
