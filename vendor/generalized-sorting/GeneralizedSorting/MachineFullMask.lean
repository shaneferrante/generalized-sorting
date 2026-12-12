import GeneralizedSorting.MachineInitialOrder

namespace GeneralizedSorting.Machine

def fullMaskBody : Code 26 := .seq (.op (.pair 12 1 12)) (.op (.right 0 0))
def fullMaskLoop : Code 26 := .loop 0 fullMaskBody
def fullMaskCode : Code 26 := .seq (.op (.copy 0 22)) (.seq (.op (.clear 1))
  (.seq (.op (.pair 1 1 1)) (.seq (.op (.clear 12)) fullMaskLoop)))

theorem fullMaskLoop_exec (N : ℕ) (xs : List Data) (s : Store 26)
    (h0 : s 0 = Data.unary N) (h1 : s 1 = Data.bit true) (h12 : s 12 = Data.list xs) :
    ∃ out, Exec fullMaskLoop s out (4 * N + 1) ∧
      out 12 = Data.list (List.replicate N (Data.bit true) ++ xs) := by
  induction N generalizing xs s with
  | zero => exact ⟨s, Exec.loop_nil h0, by simpa using h12⟩
  | succ N ih =>
    let a := (Op.pair (12 : Fin 26) 1 12).apply s
    let b := (Op.right (0 : Fin 26) 0).apply a
    have hb0 : b 0 = Data.unary N := by simp [b, a, Op.apply, h0, Data.unary, Data.right]
    have hb1 : b 1 = Data.bit true := by simpa [b, a, Op.apply] using h1
    have hb12 : b 12 = Data.list (Data.bit true :: xs) := by simp [b, a, Op.apply, h12, h1, Data.list]
    obtain ⟨out, he, ho⟩ := ih (Data.bit true :: xs) b hb0 hb1 hb12
    refine ⟨out, ?_, ?_⟩
    · have hh := Exec.loop_pair h0 (Exec.seq (Exec.op (.pair 12 1 12) s) (Exec.op (.right 0 0) a)) he
      convert hh using 1
      omega
    · simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using ho

theorem fullMaskCode_exec (N : ℕ) (s : Store 26) (h22 : s 22 = Data.unary N) :
    ∃ out, Exec fullMaskCode s out (4 * N + 9) ∧
      out 12 = Data.list (List.replicate N (Data.bit true)) := by
  let a := (Op.copy (0 : Fin 26) 22).apply s
  let b := (Op.clear (1 : Fin 26)).apply a
  let c := (Op.pair (1 : Fin 26) 1 1).apply b
  let d := (Op.clear (12 : Fin 26)).apply c
  obtain ⟨out, he, ho⟩ := fullMaskLoop_exec N [] d
    (by simpa [d, c, b, a, Op.apply] using h22)
    (by simp [d, c, b, Op.apply, Data.bit]) (by simp [d, Op.apply, Data.list])
  refine ⟨out, ?_, by simpa using ho⟩
  have hh := Exec.seq (Exec.op (.copy 0 22) s) (Exec.seq (Exec.op (.clear 1) a)
    (Exec.seq (Exec.op (.pair 1 1 1) b) (Exec.seq (Exec.op (.clear 12) c) he)))
  convert hh using 1
  omega

theorem remainingBits_univ_data (N : ℕ) :
    (remainingBits (Finset.univ : Finset (Fin N))).map Data.bit = List.replicate N (Data.bit true) := by
  simp [remainingBits]

end GeneralizedSorting.Machine
