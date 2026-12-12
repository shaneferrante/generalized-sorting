import OptimalSorting.TallyMachine
import OptimalSorting.DropKeyMachine

namespace OptimalSorting.SeedMarkMachine
open Model Incidences Finset GeneralizedSorting.Machine PhysicalCellMachine CellScanMachine TallyMachine
variable {n : ℕ} {G : Graph n}

/-- Registers 18 and 19 hold the row and column identifiers, 20 the entry mask,
21 the arcs, 22 the column being processed, and 23 the accumulating remainder. -/
def loadOps (src : Fin 26) : List (Op 26) := [.copy 9 src,.copy 6 19,.copy 8 20,.copy 10 22]
def loadColumn (src : Fin 26) : Code 26 := .seq (opsCode (loadOps src))
  (.seq (ColumnTableMachine.code.rename (low (by decide))) (.op (.copy 15 13)))

theorem load_exec (a : Incidences.Array G) (R : Finset ℕ) (y : ℕ) (value : ℕ → Data) (src : Fin 26)
    (s : Store 26) (h19 : s 19 = SplitMachine.table a true) (h20 : s 20 = liveMask a R)
    (h22 : s 22 = Data.unary y) (hv : s src = listData value (List.range a.edges.length)) :
    ∃ out c, Exec (loadColumn src) s out c ∧ c ≤ ColumnTableMachine.budget n a.edges.length+12 ∧
      out 15 = Data.list (ColumnTableMachine.columnValues a R false y value) := by
  let f := opsRun (loadOps src) s
  have hf : Exec (opsCode (loadOps src)) s f 9 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,hu13⟩ := ColumnTableMachine.column_exec a R false y value (f ∘ low (by decide))
    (by simpa [f,loadOps,opsRun,Op.apply,low,Function.comp_apply] using h19)
    (by simpa [f,loadOps,opsRun,Op.apply,low,Function.comp_apply] using h20)
    (by simpa [f,loadOps,opsRun,Op.apply,low,Function.comp_apply] using hv)
    (by simpa [f,loadOps,opsRun,Op.apply,low,Function.comp_apply] using h22)
  obtain ⟨g,hg,hr⟩ := hu.rename _ (low_inj _) f rfl
  exact ⟨_,_,Exec.seq hf (Exec.seq hg (Exec.op (.copy 15 13) g)),by omega,
    by simpa [Op.apply] using (congrFun hr 13).trans hu13⟩

def dropCore : Code 26 := .seq (.op (.copy 8 23)) (.seq (DropKeyMachine.code.rename (low (by decide))) (.op (.copy 23 13)))
def dropRow : Code 26 := .seq (opsCode [.copy 6 18,.left 10 12]) dropCore
def dropColumn : Code 26 := .seq (opsCode [.copy 6 19,.copy 10 22]) dropCore

theorem drop_exec (a : Incidences.Array G) (S : Finset ℕ) (side : Bool) (key : ℕ) (s : Store 26)
    (h6 : s 6 = SplitMachine.table a side) (h10 : s 10 = Data.unary key) (h23 : s 23 = liveMask a S) :
    ∃ out c, Exec dropCore s out c ∧ c ≤ DropKeyMachine.budget n a.edges.length+4 ∧
      out 23 = liveMask a (S.filter (fun j => a.code side j ≠ key)) := by
  let b := (Op.copy (8 : Fin 26) 23).apply s
  have hb : Exec (.op (.copy 8 23)) s b 1 := Exec.op _ _
  obtain ⟨u,c,hu,hc,hu13⟩ := DropKeyMachine.code_exec a S side key (b ∘ low (by decide))
    ((hb.frame 6 (by decide)).trans h6) (by simpa [b,Op.apply,low,Function.comp_apply] using h23)
    ((hb.frame 10 (by decide)).trans h10)
  obtain ⟨g,hg,hr⟩ := hu.rename _ (low_inj _) b rfl
  exact ⟨_,_,Exec.seq hb (Exec.seq hg (Exec.op (.copy 23 13) g)),by omega,
    by simpa [Op.apply] using (congrFun hr 13).trans hu13⟩

theorem drop_column (a : Incidences.Array G) (S : Finset ℕ) (y : ℕ) (s : Store 26)
    (h19 : s 19 = SplitMachine.table a true) (h22 : s 22 = Data.unary y) (h23 : s 23 = liveMask a S) :
    ∃ out c, Exec dropColumn s out c ∧ c ≤ DropKeyMachine.budget n a.edges.length+10 ∧
      out 23 = liveMask a (S.filter fun j => a.code true j ≠ y) := by
  let ops : List (Op 26) := [.copy 6 19,.copy 10 22]
  let d := opsRun ops s
  have hd : Exec (opsCode ops) s d 5 := opsCode_exec ..
  obtain ⟨out,c,ho,hc,hs⟩ := drop_exec a S true y d (by simp [d,ops,opsRun,Op.apply,h19])
    (by simp [d,ops,opsRun,Op.apply,h22]) ((hd.frame 23 (by decide)).trans h23)
  exact ⟨out,_,Exec.seq hd ho,by omega,hs⟩

def strip (a : Incidences.Array G) (S rows : Finset ℕ) := S.filter fun j => a.code false j ∉ rows
def applyMark : Code 26 := .branch 12 .skip dropRow

theorem apply_mark (a : Incidences.Array G) (S : Finset ℕ) (u : Option ℕ) (s : Store 26)
    (h12 : s 12 = Data.optionUnary u) (h18 : s 18 = SplitMachine.table a false) (h23 : s 23 = liveMask a S) :
    ∃ out c, Exec applyMark s out c ∧ c ≤ DropKeyMachine.budget n a.edges.length+11 ∧
      out 23 = liveMask a (strip a S u.toFinset) := by
  cases u with
  | none => exact ⟨s,_,Exec.branch_nil h12 (Exec.skip s),by omega,by simpa [strip] using h23⟩
  | some u =>
    let ops : List (Op 26) := [.copy 6 18,.left 10 12]
    let d := opsRun ops s
    have hd : Exec (opsCode ops) s d 5 := opsCode_exec ..
    obtain ⟨g,c,hg,hc,ho⟩ := drop_exec a S false u d (by simp [d,ops,opsRun,Op.apply,h18])
      (by simp [d,ops,opsRun,Op.apply,h12,Data.optionUnary,Data.left]) ((hd.frame 23 (by decide)).trans h23)
    exact ⟨g,_,Exec.branch_pair h12 (Exec.seq hd hg),by omega,by simpa [strip] using ho⟩

def markBody : Code 26 := .seq fetch applyMark
def markLoop : Code 26 := .loop 14 markBody
def markCost (n m D : ℕ) := 4*D+DropKeyMachine.budget n m+26

theorem mark_loop (a : Incidences.Array G) (R : Finset ℕ) (y : ℕ) (zs : List (Fin a.width)) (S : Finset ℕ) (s : Store 26)
    (h14 : s 14 = Data.list (zs.map fun z => Data.unary z.val))
    (h15 : s 15 = Data.list (ColumnTableMachine.columnValues a R false y (fun j => Data.unary (a.code false j))))
    (h18 : s 18 = SplitMachine.table a false) (h23 : s 23 = liveMask a S) :
    ∃ out c, Exec markLoop s out c ∧ c ≤ zs.length*markCost n a.edges.length a.width+1 ∧
      out 23 = liveMask a (strip a S (zs.filterMap (a.markAt R y)).toFinset) := by
  induction zs generalizing S s with
  | nil => exact ⟨s,1,Exec.loop_nil h14,by simp,by simpa [strip] using h23⟩
  | cons z zs ih =>
    obtain ⟨f,hf,h12,h14'⟩ := fetch_exec _ z.val (zs.map Fin.val) s
      (by simpa [List.map_map,Function.comp_def] using h14) h15
    obtain ⟨g,c,hg,hc,h23'⟩ := apply_mark a S (a.markAt R y z) f
      (h12.trans (ColumnTableMachine.mark_offset a R y z)) ((hf.frame 18 (by decide)).trans h18)
      ((hf.frame 23 (by decide)).trans h23)
    have he : Exec markBody s g (1+(4*z.val+13)+c) := Exec.seq hf hg
    obtain ⟨out,d,ho,hd,hout⟩ := ih _ g ((hg.frame 14 (by decide)).trans (by simpa [List.map_map,Function.comp_def] using h14'))
      ((he.frame 15 (by decide)).trans h15) ((he.frame 18 (by decide)).trans h18) h23'
    refine ⟨out,_,Exec.loop_pair h14 he ho,?_,?_⟩
    · simp only [markCost,List.length_cons,Nat.succ_mul] at hd ⊢; have := z.isLt; omega
    · apply hout.trans; congr 1
      ext j
      cases hv : a.markAt R y z <;> simp [strip,hv,and_assoc]

end OptimalSorting.SeedMarkMachine
