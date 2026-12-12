import GeneralizedSorting.MachineTestDraw
import GeneralizedSorting.TestDrawList
import GeneralizedSorting.MachineWrite

namespace GeneralizedSorting.Machine

def testDrawRegisters (i : Fin 14) : Fin 17 := i.castAdd 3

theorem testDrawRegisters_injective : Function.Injective testDrawRegisters := by
  intro i j hij
  apply Fin.ext
  exact congrArg (fun k : Fin 17 => k.val) hij

def testDrawCost (m R : ℕ) : ℕ := Nat.clog 2 R * (30 * m ^ 2 + 56 * m + 59) + 6

/-- m7,tape8,fallback13,counter14,trials15,reverse accumulator16. -/
def testDrawListBody : Code 17 := .seq (.op (.copy 12 15))
  (.seq (testDrawCode.rename testDrawRegisters)
    (.seq (.op (.pair 16 10 16)) (.op (.right 14 14))))

theorem testDrawListBody_exec (m R : ℕ) (fallback : Fin m) (count : ℕ) (acc : List Data)
    (tape : ℕ → Fin 2) (offset finish : ℕ) (tail : List Data)
    (hspace : offset + Nat.clog 2 R * rejectionBits m ≤ finish) (s : Store 17)
    (h7 : s 7 = Data.unary m) (h8 : s 8 = tapeData tape offset finish tail)
    (h13 : s 13 = Data.unary fallback.val) (h14 : s 14 = Data.unary (count + 1))
    (h15 : s 15 = Data.unary (Nat.clog 2 R)) (h16 : s 16 = Data.list acc) :
    ∃ out cost, Exec testDrawListBody s out cost ∧ cost ≤ testDrawCost m R + 6 ∧
      out 16 = Data.list (Data.unary (((testDrawProgram m R fallback).run tape offset).1.val) :: acc) ∧
      out 8 = tapeData tape ((testDrawProgram m R fallback).run tape offset).2 finish tail ∧
      out 14 = Data.unary count := by
  let a := (Op.copy (12 : Fin 17) 15).apply s
  obtain ⟨small, cost, he, ho10, ho8, hc⟩ := testDrawCode_exec m R fallback tape offset finish tail hspace
    (a ∘ testDrawRegisters) (by simpa [a, Op.apply, testDrawRegisters] using h7)
    (by simpa [a, Op.apply, testDrawRegisters] using h8)
    (by simpa [a, Op.apply, testDrawRegisters] using h15)
    (by simpa [a, Op.apply, testDrawRegisters] using h13)
  obtain ⟨mid, hm, hp⟩ := he.rename testDrawRegisters testDrawRegisters_injective a rfl
  have hm10 : mid 10 = Data.unary (((testDrawProgram m R fallback).run tape offset).1.val) :=
    (congrFun hp 10).trans ho10
  have hm8 := (congrFun hp 8).trans ho8
  have hm14 : mid 14 = Data.unary (count + 1) := by
    simpa [a, Op.apply] using (hm.frame 14 (by decide)).trans h14
  have hm16 : mid 16 = Data.list acc := by
    simpa [a, Op.apply] using (hm.frame 16 (by decide)).trans h16
  let b := (Op.pair (16 : Fin 17) 10 16).apply mid
  let out := (Op.right (14 : Fin 17) 14).apply b
  refine ⟨out, cost + 6, ?_, by dsimp only [testDrawCost]; omega, ?_, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 12 15) s) (Exec.seq hm
      (Exec.seq (Exec.op (.pair 16 10 16) mid) (Exec.op (.right 14 14) b)))
    convert hh using 1
    omega
  · simp [out, b, Op.apply, hm10, hm16, Data.list]
  · simpa [out, b, Op.apply] using hm8
  · simp [out, b, Op.apply, hm14, Data.unary, Data.right]

def testDrawListLoop : Code 17 := .loop 14 testDrawListBody

theorem testDrawListLoop_exec (m R : ℕ) (fallback : Fin m) (count : ℕ) (acc : List Data)
    (tape : ℕ → Fin 2) (offset finish : ℕ) (tail : List Data)
    (hspace : offset + count * (Nat.clog 2 R * rejectionBits m) ≤ finish) (s : Store 17)
    (h7 : s 7 = Data.unary m) (h8 : s 8 = tapeData tape offset finish tail)
    (h13 : s 13 = Data.unary fallback.val) (h14 : s 14 = Data.unary count)
    (h15 : s 15 = Data.unary (Nat.clog 2 R)) (h16 : s 16 = Data.list acc) :
    ∃ out cost, Exec testDrawListLoop s out cost ∧ cost ≤ count * (testDrawCost m R + 7) + 1 ∧
      out 16 = Data.list ((((RandomRAM.drawListProgram (testDrawProgram m R fallback) count).run tape offset).1.map
        (fun i => Data.unary i.val)).reverse ++ acc) ∧
      out 8 = tapeData tape ((RandomRAM.drawListProgram (testDrawProgram m R fallback) count).run tape offset).2 finish tail := by
  induction count generalizing offset s acc with
  | zero => exact ⟨s, 1, Exec.loop_nil h14, by simp, h16, h8⟩
  | succ count ih =>
    simp only [Nat.add_mul, Nat.one_mul] at hspace
    obtain ⟨mid, cb, hb, hcb, hm16, hm8, hm14⟩ := testDrawListBody_exec m R fallback count acc tape offset finish tail
      (by omega) s h7 h8 h13 h14 h15 h16
    have hoff := RandomRAM.testDrawProgram_offset_bound m R fallback tape offset
    obtain ⟨out, ct, ht, hct, ho16, ho8⟩ := ih
      (Data.unary (((testDrawProgram m R fallback).run tape offset).1.val) :: acc)
      ((testDrawProgram m R fallback).run tape offset).2 (by omega) mid
      ((hb.frame 7 (by decide)).trans h7) hm8 ((hb.frame 13 (by decide)).trans h13)
      hm14 ((hb.frame 15 (by decide)).trans h15) hm16
    refine ⟨out, 1 + cb + ct, Exec.loop_pair h14 hb ht, by nlinarith, ?_, ?_⟩
    · simpa only [RandomRAM.drawListProgram_run_succ, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using ho16
    · simpa only [RandomRAM.drawListProgram_run_succ] using ho8

def testDrawReverseRegisters : Fin 5 → Fin 17 := ![0, 16, 2, 14, 1]
theorem testDrawReverseRegisters_injective : Function.Injective testDrawReverseRegisters := by decide

def testDrawReverseCode : Code 17 := .seq (.op (.copy 14 16))
  (.seq (.op (.clear 16)) (restoreLoop.rename testDrawReverseRegisters))

theorem testDrawReverseCode_exec (xs : List Data) (s : Store 17) (h16 : s 16 = Data.list xs) :
    ∃ out, Exec testDrawReverseCode s out (6 * xs.length + 5) ∧ out 16 = Data.list xs.reverse := by
  let a := (Op.copy (14 : Fin 17) 16).apply s
  let b := (Op.clear (16 : Fin 17)).apply a
  obtain ⟨small, he, _, ho, _, _⟩ := restoreLoop_exec xs [] (b ∘ testDrawReverseRegisters)
    (by simp [b, a, Op.apply, testDrawReverseRegisters, h16])
    (by simp [b, Op.apply, testDrawReverseRegisters, Data.list])
  obtain ⟨out, hr, hp⟩ := he.rename testDrawReverseRegisters testDrawReverseRegisters_injective b rfl
  refine ⟨out, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 14 16) s) (Exec.seq (Exec.op (.clear 16) a) hr)
    convert hh using 1
    omega
  · simpa using (congrFun hp 1).trans ho

/-- Complete chronological list, with every list allocation and reversal charged. -/
def testDrawListCode : Code 17 := .seq (.op (.clear 16)) (.seq testDrawListLoop testDrawReverseCode)
def testDrawListBudget (m R count : ℕ) : ℕ := count * (testDrawCost m R + 13) + 9

theorem testDrawListCode_exec (m R : ℕ) (fallback : Fin m) (count : ℕ)
    (tape : ℕ → Fin 2) (offset finish : ℕ) (tail : List Data)
    (hspace : offset + count * (Nat.clog 2 R * rejectionBits m) ≤ finish) (s : Store 17)
    (h7 : s 7 = Data.unary m) (h8 : s 8 = tapeData tape offset finish tail)
    (h13 : s 13 = Data.unary fallback.val) (h14 : s 14 = Data.unary count)
    (h15 : s 15 = Data.unary (Nat.clog 2 R)) :
    ∃ out cost, Exec testDrawListCode s out cost ∧ cost ≤ testDrawListBudget m R count ∧
      out 16 = Data.list (((RandomRAM.drawListProgram (testDrawProgram m R fallback) count).run tape offset).1.map
        (fun i => Data.unary i.val)) ∧
      out 8 = tapeData tape ((RandomRAM.drawListProgram (testDrawProgram m R fallback) count).run tape offset).2 finish tail := by
  let a := (Op.clear (16 : Fin 17)).apply s
  obtain ⟨mid, cl, hl, hcl, hm16, hm8⟩ := testDrawListLoop_exec m R fallback count [] tape offset finish tail hspace a
    (by simpa [a, Op.apply] using h7) (by simpa [a, Op.apply] using h8)
    (by simpa [a, Op.apply] using h13) (by simpa [a, Op.apply] using h14)
    (by simpa [a, Op.apply] using h15) rfl
  simp only [List.append_nil] at hm16
  obtain ⟨out, ho, ho16⟩ := testDrawReverseCode_exec _ mid hm16
  have hlen := RandomRAM.drawListProgram_run_length (testDrawProgram m R fallback) count tape offset
  refine ⟨out, 1 + 1 + (1 + cl + (6 * count + 5)), ?_, ?_, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.clear 16) s) (Exec.seq hl ho)
    simpa only [List.length_reverse, List.length_map, hlen] using hh
  · dsimp only [testDrawListBudget]
    nlinarith
  · simpa only [List.reverse_reverse] using ho16
  · exact (ho.frame 8 (by decide)).trans hm8

end GeneralizedSorting.Machine
