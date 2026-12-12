import GeneralizedSorting.MachineListLength
import GeneralizedSorting.MachineRename

namespace GeneralizedSorting.Machine

/-- Unary addition consumes register 0, adds to register 1, clears scratch 2. -/
def addCode : Code 3 := .seq (.op (.clear 2)) lengthLoop

theorem unary_list (a : ℕ) : Data.unary a = Data.list (List.replicate a Data.nil) := by
  induction a with
  | zero => rfl
  | succ a ih => simp [Data.unary, Data.list, List.replicate_succ, ih]

theorem addCode_exec (a b : ℕ) (s : Store 3)
    (h0 : s 0 = Data.unary a) (h1 : s 1 = Data.unary b) :
    ∃ out, Exec addCode s out (4 * a + 3) ∧ out 0 = .nil ∧ out 1 = Data.unary (b + a) := by
  let t := (Op.clear (2 : Fin 3)).apply s
  obtain ⟨out, he, ho0, ho1, _⟩ := lengthLoop_exec (List.replicate a Data.nil) b t
    (by simpa [t, Op.apply, ← unary_list] using h0) (by simpa [t, Op.apply] using h1)
    (by simp [t, Op.apply])
  refine ⟨out, ?_, ho0, ?_⟩
  · have hh := Exec.seq (Exec.op (.clear 2) s) he
    convert hh using 1
    simp
    omega
  · simpa using ho1

/-- Multiply register 0 by register 1 and add to register 2. Inputs 0 and 1
are preserved. Registers 3--5 are scratch. -/
def multiplyAddRegisters : Fin 3 → Fin 6 := ![4, 2, 5]
def multiplyAddBody : Code 6 := .seq (.op (.copy 4 0))
  (.seq (addCode.rename multiplyAddRegisters) (.op (.right 3 3)))
def multiplyAddLoop : Code 6 := .loop 3 multiplyAddBody
def multiplyAddCode : Code 6 := .seq (.op (.copy 3 1)) multiplyAddLoop

theorem multiplyAddRegisters_injective : Function.Injective multiplyAddRegisters := by decide

theorem multiplyAddBody_exec (a b n : ℕ) (s : Store 6)
    (h0 : s 0 = Data.unary a) (h2 : s 2 = Data.unary n) (h3 : s 3 = Data.unary (b + 1)) :
    ∃ out, Exec multiplyAddBody s out (4 * a + 7) ∧
      out 0 = Data.unary a ∧ out 2 = Data.unary (n + a) ∧ out 3 = Data.unary b := by
  let t := (Op.copy (4 : Fin 6) 0).apply s
  obtain ⟨small, hs, _, hs1⟩ := addCode_exec a n (t ∘ multiplyAddRegisters)
    (by simpa [multiplyAddRegisters, Function.comp_def, t, Op.apply] using h0)
    (by simpa [multiplyAddRegisters, Function.comp_def, t, Op.apply] using h2)
  obtain ⟨mid, hm, hp⟩ := hs.rename multiplyAddRegisters multiplyAddRegisters_injective t rfl
  let out := (Op.right (3 : Fin 6) 3).apply mid
  have hm2 : mid 2 = Data.unary (n + a) := (congrFun hp 1).trans hs1
  have hm3 : mid 3 = Data.unary (b + 1) := by
    have hf := hm.frame 3 (by decide)
    simpa [t, Op.apply] using hf.trans h3
  have he : Exec multiplyAddBody s out (4 * a + 7) := by
    have hh := Exec.seq (Exec.op (.copy 4 0) s) (Exec.seq hm (Exec.op (.right 3 3) mid))
    convert hh using 1
    omega
  refine ⟨out, he, (he.frame 0 (by decide)).trans h0, ?_, ?_⟩
  · simpa [out, Op.apply] using hm2
  · simp [out, Op.apply, hm3, Data.unary, Data.right]

theorem multiplyAddLoop_exec (a b n : ℕ) (s : Store 6)
    (h0 : s 0 = Data.unary a) (h2 : s 2 = Data.unary n) (h3 : s 3 = Data.unary b) :
    ∃ out, Exec multiplyAddLoop s out (b * (4 * a + 8) + 1) ∧
      out 0 = Data.unary a ∧ out 2 = Data.unary (n + a * b) ∧ out 3 = .nil := by
  induction b generalizing n s with
  | zero =>
    refine ⟨s, ?_, h0, by simpa using h2, h3⟩
    simpa using (Exec.loop_nil (body := multiplyAddBody) h3)
  | succ b ih =>
    obtain ⟨mid, hm, hm0, hm2, hm3⟩ := multiplyAddBody_exec a b n s h0 h2 h3
    obtain ⟨out, ho, ho0, ho2, ho3⟩ := ih (n + a) mid hm0 hm2 hm3
    refine ⟨out, ?_, ho0, ?_, ho3⟩
    · have hh := Exec.loop_pair (r := (3 : Fin 6)) (by simpa only [Data.unary] using h3) hm ho
      convert hh using 1
      ring
    · convert ho2 using 2
      ring

theorem multiplyAddCode_exec (a b n : ℕ) (s : Store 6)
    (h0 : s 0 = Data.unary a) (h1 : s 1 = Data.unary b) (h2 : s 2 = Data.unary n) :
    ∃ out, Exec multiplyAddCode s out (b * (4 * a + 8) + 3) ∧
      out 2 = Data.unary (a * b + n) ∧ out 0 = s 0 ∧ out 1 = s 1 := by
  let t := (Op.copy (3 : Fin 6) 1).apply s
  obtain ⟨out, ho, _, ho2, _⟩ := multiplyAddLoop_exec a b n t
    (by simpa [t, Op.apply] using h0) (by simpa [t, Op.apply] using h2) (by simpa [t, Op.apply] using h1)
  have he : Exec multiplyAddCode s out (b * (4 * a + 8) + 3) := by
    have hh := Exec.seq (Exec.op (.copy 3 1) s) ho
    convert hh using 1
    omega
  exact ⟨out, he, by simpa [Nat.add_comm] using ho2, he.frame 0 (by decide), he.frame 1 (by decide)⟩

end GeneralizedSorting.Machine
