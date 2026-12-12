import GeneralizedSorting.MachineArithmetic

namespace GeneralizedSorting.Machine

def product26Registers : Fin 6 → Fin 26 := Fin.castLE (by decide)
def add26Registers : Fin 3 → Fin 26 := Fin.castLE (by decide)
theorem product26Registers_injective : Function.Injective product26Registers := by decide
theorem add26Registers_injective : Function.Injective add26Registers := by decide

/-- Read two public or scratch pointers, then compute their product into2.
The second source must differ from0 because the first copy overwrites0. -/
def product26Code (a b : Fin 26) : Code 26 := .seq (.op (.copy 0 a))
  (.seq (.op (.copy 1 b)) (.seq (.op (.clear 2)) (multiplyAddCode.rename product26Registers)))

theorem product26Code_exec (a b : Fin 26) (hb : b ≠ 0) (x y : ℕ) (s : Store 26)
    (hx : s a = Data.unary x) (hy : s b = Data.unary y) :
    ∃ out, Exec (product26Code a b) s out (y * (4 * x + 8) + 9) ∧ out 2 = Data.unary (x * y) := by
  let s1 := (Op.copy (0 : Fin 26) a).apply s
  let s2 := (Op.copy (1 : Fin 26) b).apply s1
  let s3 := (Op.clear (2 : Fin 26)).apply s2
  obtain ⟨small, he, ho, _, _⟩ := multiplyAddCode_exec x y 0 (s3 ∘ product26Registers)
    (by simp [s3, s2, s1, Op.apply, product26Registers, hx])
    (by simp [s3, s2, s1, Op.apply, product26Registers, hb, hy])
    (by simp [s3, Op.apply, product26Registers, Data.unary])
  obtain ⟨out, hr, hp⟩ := he.rename product26Registers product26Registers_injective s3 rfl
  refine ⟨out, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 0 a) s)
      (Exec.seq (Exec.op (.copy 1 b) s1) (Exec.seq (Exec.op (.clear 2) s2) hr))
    convert hh using 1
    omega
  · simpa using (congrFun hp 2).trans ho

def double26Code : Code 26 := .seq (.op (.copy 0 2))
  (.seq (.op (.copy 1 2)) (.seq (addCode.rename add26Registers) (.op (.copy 0 1))))

theorem double26Code_exec (x : ℕ) (s : Store 26) (h2 : s 2 = Data.unary x) :
    ∃ out, Exec double26Code s out (4 * x + 9) ∧ out 0 = Data.unary (2 * x) := by
  let s1 := (Op.copy (0 : Fin 26) 2).apply s
  let s2 := (Op.copy (1 : Fin 26) 2).apply s1
  obtain ⟨small, he, _, ho⟩ := addCode_exec x x (s2 ∘ add26Registers)
    (by simp [s2, s1, Op.apply, add26Registers, h2])
    (by simp [s2, s1, Op.apply, add26Registers, h2])
  obtain ⟨mid, hr, hp⟩ := he.rename add26Registers add26Registers_injective s2 rfl
  let out := (Op.copy (0 : Fin 26) 1).apply mid
  refine ⟨out, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 0 2) s)
      (Exec.seq (Exec.op (.copy 1 2) s1) (Exec.seq hr (Exec.op (.copy 0 1) mid)))
    convert hh using 1
    omega
  · have hm : mid 1 = Data.unary (x + x) := (congrFun hp 1).trans ho
    simpa [out, Op.apply, two_mul] using hm

end GeneralizedSorting.Machine
