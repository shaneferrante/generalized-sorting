import GeneralizedSorting.MachineSourceSemantics
import GeneralizedSorting.MachineWrite

namespace GeneralizedSorting.Machine

/-- Persistent registers: 11 public columns, 12 remaining mask, 13 fuel,
14 reversed output. Registers 0--10 and 16 are scratch; 15 is final output. -/
def topoPickRegisters : Fin 11 → Fin 17 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def topoWriteRegisters : Fin 5 → Fin 17 := ![3, 12, 10, 5, 6]
def topoReverseRegisters : Fin 5 → Fin 17 := ![0, 15, 1, 14, 16]
theorem topoPickRegisters_injective : Function.Injective topoPickRegisters := by decide
theorem topoWriteRegisters_injective : Function.Injective topoWriteRegisters := by decide
theorem topoReverseRegisters_injective : Function.Injective topoReverseRegisters := by decide

def topoPick : Code 17 := .seq (.op (.copy 0 11))
  (.seq (.op (.copy 1 12)) (pickSourceCode.rename topoPickRegisters))
def topoAccept : Code 17 := .seq (.op (.left 3 4)) (.seq (.op (.pair 14 3 14))
  (.seq (writeCode.rename topoWriteRegisters) (.op (.right 13 13))))
def topoBody : Code 17 := .seq topoPick (.branch 4 (.op (.clear 13)) topoAccept)
def topoLoop : Code 17 := .loop 13 topoBody

def topoCode : Code 17 := .seq (.op (.clear 14))
  (.seq topoLoop (.seq (.op (.clear 15)) (restoreLoop.rename topoReverseRegisters)))

def topoIterationBudget (N : ℕ) : ℕ := 12 * N * N + 38 * N + 40

theorem topoPick_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N))
    (s : Store 17) (h11 : s 11 = columnsData (directedColumns Q))
    (h12 : s 12 = Data.list ((remainingBits S).map Data.bit)) :
    ∃ out c, Exec topoPick s out c ∧ c ≤ 12 * N * N + 24 * N + 13 ∧
      out 4 = Data.optionUnary ((pickSource Q S).map Fin.val) ∧ out 10 = .nil := by
  let a := (Op.copy (0 : Fin 17) 11).apply s
  let b := (Op.copy (1 : Fin 17) 12).apply a
  obtain ⟨small, c, he, hc, ho⟩ := pickSourceCode_correct Q S (b ∘ topoPickRegisters)
    (by simpa [b, a, Op.apply, topoPickRegisters] using h11)
    (by simpa [b, a, Op.apply, topoPickRegisters] using h12)
  obtain ⟨out, hout, hp⟩ := he.rename topoPickRegisters topoPickRegisters_injective b rfl
  have hzero : small 10 = .nil := by
    cases he with
    | seq h3 rest =>
      cases rest with
      | seq h4 rest =>
        cases rest with
        | seq h10 rest =>
          cases h10
          exact rest.frame 10 (by decide)
  refine ⟨out, c + 4, ?_, by omega, (congrFun hp 4).trans ho, (congrFun hp 10).trans hzero⟩
  have hh := Exec.seq (Exec.op (.copy 0 11) s) (Exec.seq (Exec.op (.copy 1 12) a) hout)
  convert hh using 1
  omega

theorem topoAccept_exec {N : ℕ} (S : Finset (Fin N)) (v : Fin N) (fuel : ℕ)
    (acc : List Data) (s : Store 17) (h4 : s 4 = Data.optionUnary (some v.val))
    (h10 : s 10 = .nil) (h12 : s 12 = Data.list ((remainingBits S).map Data.bit))
    (h13 : s 13 = Data.unary (fuel + 1)) (h14 : s 14 = Data.list acc) :
    ∃ out, Exec topoAccept s out (14 * v.val + 15) ∧
      out 12 = Data.list ((remainingBits (S.erase v)).map Data.bit) ∧
      out 13 = Data.unary fuel ∧ out 14 = Data.list (Data.unary v.val :: acc) := by
  let a := (Op.left (3 : Fin 17) 4).apply s
  let b := (Op.pair (14 : Fin 17) 3 14).apply a
  have hb3 : b 3 = Data.unary v.val := by simp [b, a, Op.apply, h4, Data.optionUnary, Data.left]
  have hb12 : b 12 = Data.list ((remainingBits S).map Data.bit) := by simpa [b, a, Op.apply] using h12
  have hb10 : b 10 = Data.bit false := by simpa [b, a, Op.apply, Data.bit] using h10
  obtain ⟨small, hw, ho⟩ := writeCode_set_exec v.val ((remainingBits S).map Data.bit) (Data.bit false)
    (b ∘ topoWriteRegisters) (by simp only [List.length_map, remainingBits_length]; exact v.isLt) hb3 hb12 hb10
  obtain ⟨mid, hm, hp⟩ := hw.rename topoWriteRegisters topoWriteRegisters_injective b rfl
  have hm12 : mid 12 = Data.list ((remainingBits (S.erase v)).map Data.bit) := by
    simpa only [remainingBits_erase, List.map_set] using (congrFun hp 1).trans ho
  have hm13 : mid 13 = Data.unary (fuel + 1) := by
    simpa [b, a, Op.apply] using (hm.frame 13 (by decide)).trans h13
  have hm14 : mid 14 = Data.list (Data.unary v.val :: acc) := by
    have hh := hm.frame 14 (by decide)
    simpa [b, a, Op.apply, h4, h14, Data.optionUnary, Data.left, Data.list] using hh
  let out := (Op.right (13 : Fin 17) 13).apply mid
  refine ⟨out, ?_, ?_, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.left 3 4) s) (Exec.seq (Exec.op (.pair 14 3 14) a)
      (Exec.seq hm (Exec.op (.right 13 13) mid)))
    convert hh using 1
    omega
  · simpa [out, Op.apply] using hm12
  · simp [out, Op.apply, hm13, Data.unary, Data.right]
  · simpa [out, Op.apply] using hm14

theorem topoLoop_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N))
    (fuel : ℕ) (acc : List Data) (s : Store 17)
    (h11 : s 11 = columnsData (directedColumns Q))
    (h12 : s 12 = Data.list ((remainingBits S).map Data.bit))
    (h13 : s 13 = Data.unary fuel) (h14 : s 14 = Data.list acc) :
    ∃ out c, Exec topoLoop s out c ∧ c ≤ fuel * topoIterationBudget N + 1 ∧ out 13 = .nil ∧
      out 14 = Data.list (((topoListFuel Q fuel S).map (fun v => Data.unary v.val)).reverse ++ acc) := by
  induction fuel generalizing S acc s with
  | zero => exact ⟨s, 1, Exec.loop_nil h13, by simp, h13, by simpa [topoListFuel] using h14⟩
  | succ fuel ih =>
    obtain ⟨mid, cp, hp, hcp, hp4, hp10⟩ := topoPick_exec Q S s h11 h12
    have hp11 := (hp.frame 11 (by decide)).trans h11
    have hp12 := (hp.frame 12 (by decide)).trans h12
    have hp13 := (hp.frame 13 (by decide)).trans h13
    have hp14 := (hp.frame 14 (by decide)).trans h14
    cases hs : pickSource Q S with
    | none =>
      have hp4' : mid 4 = .nil := by simpa [hs, Data.optionUnary] using hp4
      let out := (Op.clear (13 : Fin 17)).apply mid
      have ho13 : out 13 = .nil := by simp [out, Op.apply]
      have body : Exec topoBody s out (cp + 3) := by
        have hh := Exec.seq hp (Exec.branch_nil (b := topoAccept) hp4' (Exec.op (.clear 13) mid))
        convert hh using 1
        omega
      refine ⟨out, 1 + (cp + 3) + 1, Exec.loop_pair h13 body (Exec.loop_nil ho13), ?_, ho13, ?_⟩
      · simp only [topoIterationBudget]
        nlinarith
      · simpa [out, Op.apply, topoListFuel, hs] using hp14
    | some v =>
      have hp4' : mid 4 = Data.optionUnary (some v.val) := by simpa [hs] using hp4
      obtain ⟨next, hn, hn12, hn13, hn14⟩ := topoAccept_exec S v fuel acc mid hp4' hp10 hp12 hp13 hp14
      have hn11 := (hn.frame 11 (by decide)).trans hp11
      obtain ⟨out, ct, ht, hct, ht13, ht14⟩ := ih (S.erase v) (Data.unary v.val :: acc) next hn11 hn12 hn13 hn14
      have body : Exec topoBody s next (cp + 14 * v.val + 17) := by
        have hh := Exec.seq hp (Exec.branch_pair (a := .op (.clear 13)) hp4' hn)
        convert hh using 1
        omega
      refine ⟨out, 1 + (cp + 14 * v.val + 17) + ct, Exec.loop_pair h13 body ht, ?_, ht13, ?_⟩
      · have hv := v.isLt
        simp only [topoIterationBudget] at hct ⊢
        nlinarith
      · simpa [topoListFuel, hs, List.reverse_cons, List.append_assoc] using ht14

theorem topoListFuel_length_le {N : ℕ} (Q : Finset (Fin N × Fin N)) (fuel : ℕ) (S : Finset (Fin N)) :
    (topoListFuel Q fuel S).length ≤ fuel := by
  induction fuel generalizing S with
  | zero => simp [topoListFuel]
  | succ fuel ih =>
    simp only [topoListFuel]
    split
    · simp
    · simpa using Nat.succ_le_succ (ih _)

theorem topoCode_correct {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N))
    (fuel : ℕ) (s : Store 17) (h11 : s 11 = columnsData (directedColumns Q))
    (h12 : s 12 = Data.list ((remainingBits S).map Data.bit)) (h13 : s 13 = Data.unary fuel) :
    ∃ out c, Exec topoCode s out c ∧ c ≤ fuel * (12 * N * N + 38 * N + 46) + 7 ∧
      out 15 = Data.list ((topoListFuel Q fuel S).map (fun v => Data.unary v.val)) := by
  let a := (Op.clear (14 : Fin 17)).apply s
  obtain ⟨mid, c, hm, hc, _, hm14⟩ := topoLoop_exec Q S fuel [] a
    (by simpa [a, Op.apply] using h11) (by simpa [a, Op.apply] using h12)
    (by simpa [a, Op.apply] using h13) (by simp [a, Op.apply, Data.list])
  let b := (Op.clear (15 : Fin 17)).apply mid
  obtain ⟨small, hr, _, ho, _, _⟩ := restoreLoop_exec
    ((topoListFuel Q fuel S).map (fun v => Data.unary v.val)).reverse [] (b ∘ topoReverseRegisters)
    (by simpa [b, Op.apply, topoReverseRegisters] using hm14) (by simp [b, Op.apply, topoReverseRegisters, Data.list])
  obtain ⟨out, hout, hp⟩ := hr.rename topoReverseRegisters topoReverseRegisters_injective b rfl
  refine ⟨out, c + 6 * (topoListFuel Q fuel S).length + 6, ?_, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.clear 14) s) (Exec.seq hm (Exec.seq (Exec.op (.clear 15) mid) hout))
    convert hh using 1
    simp
    omega
  · have hl := topoListFuel_length_le Q fuel S
    simp only [topoIterationBudget] at hc
    nlinarith
  · simpa using (congrFun hp 1).trans ho

end GeneralizedSorting.Machine
