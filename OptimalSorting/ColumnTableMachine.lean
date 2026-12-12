import OptimalSorting.PhysicalCellMachine
import OptimalSorting.ColumnSlots

namespace OptimalSorting.ColumnTableMachine
open GeneralizedSorting GeneralizedSorting.Machine CellScanMachine

def entry (live : Bool) (x : Data) := if live then Data.pair x .nil else .nil

def encodeHead : Code 14 := .seq (.op (.left 3 8)) (.branch 3 (.op (.clear 4))
  (opsCode [.left 4 9,.pair 4 4 13]))

theorem encode_head (b : Bool) (x f v : Data) (s : Store 14)
    (h8 : s 8 = .pair (Data.bit b) f) (h9 : s 9 = .pair x v) (hn : s 13 = .nil) :
    ∃ t c, Exec encodeHead s t c ∧ c ≤ 8 ∧ t 4 = entry b x := by
  let a := (Op.left (3 : Fin 14) 8).apply s
  have ha : Exec (.op (.left 3 8)) s a 1 := Exec.op _ _
  have ha3 : a 3 = Data.bit b := by simp [a,Op.apply,h8,Data.left]
  cases b with
  | false => exact ⟨_,_,Exec.seq ha (Exec.branch_nil ha3 (Exec.op (.clear 4) a)),by decide,rfl⟩
  | true =>
    let ops : List (Op 14) := [.left 4 9,.pair 4 4 13]
    have he : Exec (opsCode ops) a (opsRun ops a) 5 := opsCode_exec ..
    exact ⟨_,_,Exec.seq ha (Exec.branch_pair ha3 he),by decide,by simp [ops,opsRun,a,Op.apply,h9,hn,Data.left,entry]⟩

def advance : List (Op 14) := [.right 6 6,.right 8 8,.right 9 9]
def body : Code 14 := .seq encodeHead (.seq (equal 6 10)
  (.seq (.branch 2 .skip (.op (.pair 12 4 12))) (opsCode advance)))
def loop : Code 14 := .loop 6 body

def values {α : Type} (col : α → ℕ) (live : α → Bool) (value : α → Data) (y : ℕ) (xs : List α) :=
  (xs.filter (fun j => decide (col j=y))).map fun j => entry (live j) (value j)

theorem loop_exec {α : Type} (col : α → ℕ) (live : α → Bool) (value : α → Data) (y B : ℕ) (xs : List α)
    (bound : ∀ j∈xs, col j ≤ B) (acc : List Data) (s : Store 14)
    (h6 : s 6 = listData (fun j => Data.unary (col j)) xs)
    (h8 : s 8 = listData (fun j => Data.bit (live j)) xs) (h9 : s 9 = listData value xs)
    (h10 : s 10 = Data.unary y) (h12 : s 12 = Data.list acc) (h13 : s 13 = .nil) :
    ∃ t c, Exec loop s t c ∧ c ≤ xs.length*(7*B+37)+1 ∧ t 12 = Data.list ((values col live value y xs).reverse ++ acc) := by
  induction xs generalizing acc s with
  | nil => exact ⟨s,1,Exec.loop_nil h6,by simp,by simpa [values] using h12⟩
  | cons j js ih =>
    obtain ⟨a,c,ha,hc,h4⟩ := encode_head (live j) (value j) _ _ s h8 h9 h13
    obtain ⟨b,z,hb,hz,h2⟩ := equal_exec 6 10 (by decide) (col j) y _ a
      ((ha.frame 6 (by decide)).trans h6) ((ha.frame 10 (by decide)).trans h10)
    have hb4 := (hb.frame 4 (by decide)).trans h4
    have hb12 := (hb.frame 12 (by decide)).trans ((ha.frame 12 (by decide)).trans h12)
    let acc' := if col j=y then entry (live j) (value j) :: acc else acc
    obtain ⟨d,hd,hd12⟩ : ∃ d, Exec (.branch 2 .skip (.op (.pair 12 4 12))) b d 2 ∧ d 12 = Data.list acc' := by
      by_cases he : col j=y
      · exact ⟨_,Exec.branch_pair (by simpa [he,Data.bit] using h2) (Exec.op _ b),
          by simp [Op.apply,acc',he,hb4,hb12,Data.list]⟩
      · exact ⟨b,Exec.branch_nil (by simpa [he,Data.bit] using h2) (Exec.skip _),by simpa [acc',he] using hb12⟩
    let f := opsRun advance d
    have hf : Exec (opsCode advance) d f 7 := opsCode_exec ..
    have hbody : Exec body s f (1+c+(1+z+(1+2+7))) := Exec.seq ha (Exec.seq hb (Exec.seq hd hf))
    have hd6 := (hd.frame 6 (by decide)).trans ((hb.frame 6 (by decide)).trans ((ha.frame 6 (by decide)).trans h6))
    have hd8 := (hd.frame 8 (by decide)).trans ((hb.frame 8 (by decide)).trans ((ha.frame 8 (by decide)).trans h8))
    have hd9 := (hd.frame 9 (by decide)).trans ((hb.frame 9 (by decide)).trans ((ha.frame 9 (by decide)).trans h9))
    obtain ⟨t,k,ht,hk,ho⟩ := ih (fun j hj => bound j (.tail _ hj)) acc' f
      (by simp [f,advance,opsRun,Op.apply,hd6,listData,Data.list,Data.right])
      (by simp [f,advance,opsRun,Op.apply,hd8,listData,Data.list,Data.right])
      (by simp [f,advance,opsRun,Op.apply,hd9,listData,Data.list,Data.right])
      ((hbody.frame 10 (by decide)).trans h10) ((hf.frame 12 (by decide)).trans hd12)
      ((hbody.frame 13 (by decide)).trans h13)
    refine ⟨t,_,Exec.loop_pair h6 hbody ht,?_,?_⟩
    · have := bound j (by simp); rw [List.length_cons,Nat.succ_mul js.length]; omega
    · by_cases he : col j=y <;> simpa [values,acc',he] using ho

def reverseRegs : Fin 5 → Fin 14 := ![0,13,1,12,3]
theorem reverse_inj : Function.Injective reverseRegs := by decide
def code : Code 14 := .seq (opsCode [.clear 12,.clear 13]) (.seq loop (restoreLoop.rename reverseRegs))

theorem code_exec {α : Type} (col : α → ℕ) (live : α → Bool) (value : α → Data) (y B : ℕ) (xs : List α)
    (bound : ∀ j∈xs, col j ≤ B) (s : Store 14) (h6 : s 6 = listData (fun j => Data.unary (col j)) xs)
    (h8 : s 8 = listData (fun j => Data.bit (live j)) xs) (h9 : s 9 = listData value xs) (h10 : s 10 = Data.unary y) :
    ∃ t c, Exec code s t c ∧ c ≤ xs.length*(7*B+43)+9 ∧ t 13 = Data.list (values col live value y xs) := by
  let ops : List (Op 14) := [.clear 12,.clear 13]
  let a := opsRun ops s
  have ha : Exec (opsCode ops) s a 5 := opsCode_exec ..
  obtain ⟨b,c,hb,hc,h12⟩ := loop_exec col live value y B xs bound [] a
    ((ha.frame 6 (by decide)).trans h6) ((ha.frame 8 (by decide)).trans h8)
    ((ha.frame 9 (by decide)).trans h9) ((ha.frame 10 (by decide)).trans h10) rfl rfl
  let data := values col live value y xs
  obtain ⟨z,hz,_,ho,_,_⟩ := restoreLoop_exec data.reverse [] (b ∘ reverseRegs)
    (by simpa [reverseRegs,data] using h12) (by simpa [reverseRegs,a,ops,opsRun,Op.apply,Data.list] using hb.frame 13 (by decide))
  obtain ⟨t,ht,hr⟩ := hz.rename _ reverse_inj b rfl
  refine ⟨t,_,Exec.seq ha (Exec.seq hb ht),?_,by simpa [data] using (congrFun hr 1).trans ho⟩
  simp only [data,values,List.length_reverse,List.length_map]
  have hh := List.length_filter_le (fun j => decide (col j=y)) xs
  rw [show 7*B+43=7*B+37+6 by omega,Nat.mul_add xs.length _ 6]; omega

end OptimalSorting.ColumnTableMachine
