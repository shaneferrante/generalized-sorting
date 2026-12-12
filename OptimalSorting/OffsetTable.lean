import OptimalSorting.VectorMachine

namespace OptimalSorting.OffsetTable
open GeneralizedSorting.Machine

def step : Code 2 := .seq (.op (.right 0 0)) (.op (.pair 1 0 1))
def loop : Code 2 := .loop 0 step
def code : Code 2 := .seq (.op (.clear 1)) loop

theorem loop_exec (d : ℕ) (acc : List Data) (s : Store 2) (h0 : s 0 = Data.unary d) (h1 : s 1 = Data.list acc) :
    ∃ out, Exec loop s out (4*d+1) ∧ out 1 = Data.list (((List.range d).map Data.unary) ++ acc) := by
  induction d generalizing s acc with
  | zero => exact ⟨s,Exec.loop_nil h0,by simpa using h1⟩
  | succ d ih =>
    let a := (Op.right (0 : Fin 2) 0).apply s
    let b := (Op.pair (1 : Fin 2) 0 1).apply a
    have he : Exec step s b 3 := Exec.seq (Exec.op _ _) (Exec.op _ _)
    have ha0 : a 0 = Data.unary d := by simp [a,Op.apply,h0,Data.unary,Data.right]
    have hb0 : b 0 = Data.unary d := by simpa [b,Op.apply] using ha0
    have hb1 : b 1 = Data.list (Data.unary d :: acc) := by simp [b,Op.apply,a,h0,h1,Data.unary,Data.right,Data.list]
    obtain ⟨out,ho,hout⟩ := ih _ b hb0 hb1
    exact ⟨out,by convert Exec.loop_pair h0 he ho using 1; omega,by simpa [List.range_succ] using hout⟩

theorem code_exec (d : ℕ) (s : Store 2) (h0 : s 0 = Data.unary d) :
    ∃ out, Exec code s out (4*d+3) ∧ out 1 = Data.list (List.ofFn (fun z : Fin d => Data.unary z.val)) := by
  let a := (Op.clear (1 : Fin 2)).apply s
  have ha : Exec (.op (.clear 1)) s a 1 := Exec.op _ _
  obtain ⟨out,ho,h1⟩ := loop_exec d [] a ((ha.frame 0 (by decide)).trans h0) rfl
  have hh : (List.range d).map Data.unary = List.ofFn (fun j : Fin d => Data.unary j.val) := by
    apply List.ext_getElem <;> simp
  exact ⟨out,by convert Exec.seq ha ho using 1; omega,by simpa [hh] using h1⟩

end OptimalSorting.OffsetTable
