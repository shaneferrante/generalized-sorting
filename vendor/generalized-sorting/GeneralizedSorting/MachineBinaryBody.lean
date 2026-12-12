import GeneralizedSorting.MachineBitValue

namespace GeneralizedSorting.Machine

def binaryAddRegisters : Fin 3 → Fin 7 := Fin.castLE (by decide)
def binaryDoubleRegisters : Fin 3 → Fin 7 := ![0, 3, 2]
theorem binaryAddRegisters_injective : Function.Injective binaryAddRegisters := by decide
theorem binaryDoubleRegisters_injective : Function.Injective binaryDoubleRegisters := by decide

def binaryAdd : Code 7 := .branch 6 .skip
  (.seq (.op (.copy 0 3)) (addCode.rename binaryAddRegisters))
def binaryDouble : Code 7 := .seq (.op (.copy 0 3)) (addCode.rename binaryDoubleRegisters)

theorem binaryAdd_exec (b : Fin 2) (a p : ℕ) (s : Store 7)
    (h1 : s 1 = Data.unary a) (h3 : s 3 = Data.unary p) (h6 : s 6 = Data.unary b.val) :
    ∃ out c, Exec binaryAdd s out c ∧ c ≤ 4 * p + 6 ∧
      out 1 = Data.unary (a + b.val * p) := by
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl
  · exact ⟨s, 2, Exec.branch_nil h6 (Exec.skip s), by omega, by simpa using h1⟩
  · let t := (Op.copy (0 : Fin 7) 3).apply s
    obtain ⟨small, he, _, ho⟩ := addCode_exec p a (t ∘ binaryAddRegisters)
      (by simp [t, Op.apply, binaryAddRegisters, h3])
      (by simpa [t, Op.apply, binaryAddRegisters] using h1)
    obtain ⟨out, hout, hp⟩ := he.rename binaryAddRegisters binaryAddRegisters_injective t rfl
    refine ⟨out, 4 * p + 6, ?_, le_rfl, ?_⟩
    · have hh := Exec.branch_pair (a := .skip) h6 (Exec.seq (Exec.op (.copy 0 3) s) hout)
      convert hh using 1
      omega
    · simpa using (congrFun hp 1).trans ho

theorem binaryDouble_exec (p : ℕ) (s : Store 7) (h3 : s 3 = Data.unary p) :
    ∃ out, Exec binaryDouble s out (4 * p + 5) ∧ out 3 = Data.unary (2 * p) := by
  let t := (Op.copy (0 : Fin 7) 3).apply s
  obtain ⟨small, he, _, ho⟩ := addCode_exec p p (t ∘ binaryDoubleRegisters)
    (by simp [t, Op.apply, binaryDoubleRegisters, h3])
    (by simpa [t, Op.apply, binaryDoubleRegisters] using h3)
  obtain ⟨out, hout, hp⟩ := he.rename binaryDoubleRegisters binaryDoubleRegisters_injective t rfl
  refine ⟨out, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 0 3) s) hout
    convert hh using 1
    omega
  · simpa [two_mul] using (congrFun hp 1).trans ho

def binaryBody : Code 7 := .seq (.op (.left 6 4)) (.seq binaryAdd
  (.seq binaryDouble (.seq (.op (.right 4 4)) (.op (.right 5 5)))))

theorem binaryBody_exec (b : Fin 2) (tail : List Data) (a p count : ℕ) (s : Store 7)
    (h1 : s 1 = Data.unary a) (h3 : s 3 = Data.unary p)
    (h4 : s 4 = Data.list (Data.unary b.val :: tail)) (h5 : s 5 = Data.unary (count + 1)) :
    ∃ out c, Exec binaryBody s out c ∧ c ≤ 8 * p + 18 ∧
      out 1 = Data.unary (a + b.val * p) ∧ out 3 = Data.unary (2 * p) ∧
      out 4 = Data.list tail ∧ out 5 = Data.unary count := by
  let t := (Op.left (6 : Fin 7) 4).apply s
  obtain ⟨u, ca, ha, hca, hu1⟩ := binaryAdd_exec b a p t
    (by simpa [t, Op.apply] using h1) (by simpa [t, Op.apply] using h3)
    (by simp [t, Op.apply, h4, Data.list, Data.left])
  have hu3 : u 3 = Data.unary p := by simpa [t, Op.apply] using (ha.frame 3 (by decide)).trans h3
  obtain ⟨v, hv, hv3⟩ := binaryDouble_exec p u hu3
  have hv1 := (hv.frame 1 (by decide)).trans hu1
  have hv4 : v 4 = Data.list (Data.unary b.val :: tail) := by
    simpa [t, Op.apply] using (hv.frame 4 (by decide)).trans ((ha.frame 4 (by decide)).trans h4)
  have hv5 : v 5 = Data.unary (count + 1) := by
    simpa [t, Op.apply] using (hv.frame 5 (by decide)).trans ((ha.frame 5 (by decide)).trans h5)
  let w := (Op.right (4 : Fin 7) 4).apply v
  let out := (Op.right (5 : Fin 7) 5).apply w
  refine ⟨out, ca + 4 * p + 12, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.left 6 4) s) (Exec.seq ha
      (Exec.seq hv (Exec.seq (Exec.op (.right 4 4) v) (Exec.op (.right 5 5) w))))
    convert hh using 1
    omega
  · simpa [out, w, Op.apply] using hv1
  · simpa [out, w, Op.apply] using hv3
  · simp [out, w, Op.apply, hv4, Data.list, Data.right]
  · simp [out, w, Op.apply, hv5, Data.unary, Data.right]

end GeneralizedSorting.Machine
