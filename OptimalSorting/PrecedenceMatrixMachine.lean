import OptimalSorting.PredecessorColumnMachine

namespace OptimalSorting.PrecedenceMatrixMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine
open CellScanMachine SparseMark WitnessFilterMachine SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (hr : r≤26) : Fin r → Fin 26 := Fin.castLE hr
theorem low_inj {r : ℕ} (hr : r≤26) : Function.Injective (low hr) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 26 => j.val) e)

def rowData (S : Finset ℕ) := Data.list ((sortRows S).map Data.unary)

structure Inputs (a : Incidences.Array G) (I : Finset ℕ) (rev : Bool) (M : ℕ) (s : Store 26) : Prop where
  zeroRow : s 20 = Data.unary M
  indices : s 21 = rowData I
  cols : s 22 = SplitMachine.table a (!rev)
  rows : s 23 = SplitMachine.table a rev

def readGroup : List (Op 26) := [.left 6 19,.right 19 19]
def setupColumn : List (Op 26) := [.copy 8 1,.copy 6 23,.copy 7 21,.copy 9 22,.copy 13 20]
def column : Code 26 := .seq (opsCode readGroup) (.seq (LabelBitmapMachine.code.rename (low (by decide)))
  (.seq (opsCode setupColumn) (PredecessorColumnMachine.loop.rename (low (by decide)))))
def columnCost (n m r w : ℕ) := r*(14*(n+m+1)^2+16)+w*PredecessorColumnMachine.oneCost n m+29

theorem column_exec (a : Incidences.Array G) (I : Finset ℕ) (hI : I⊆a.allSlots) (rev : Bool)
    (M : ℕ) (colBound : ∀ j∈I, a.code (!rev) j<M) (T : Finset ℕ) (rowBound : ∀ x∈T, x≤(n+a.edges.length+1)^2)
    (tail : Data) (s : Store 26) (hin : Inputs a I rev M s) (h19 : s 19 = .pair (rowData T) tail) :
    ∃ out c, Exec column s out c ∧ c≤columnCost n a.edges.length T.card I.card ∧ out 19 = tail ∧
      out 13 = bitmap (WitnessIndexMask.bits M (PredecessorColumnMachine.parents a rev T I)) := by
  let d := opsRun readGroup s
  have hd : Exec (opsCode readGroup) s d 5 := opsCode_exec ..
  obtain ⟨u,c,bs,hu,hc,hu1,_,hrep⟩ := LabelBitmapMachine.code_exec (sortRows T) ((n+a.edges.length+1)^2)
    (fun j hj => rowBound j ((mem_sort _).mp hj)) (d ∘ low (by decide))
    (by simp [d,readGroup,opsRun,Op.apply,h19,rowData,Data.left,low,Function.comp_apply])
  obtain ⟨g,hg,rep⟩ := hu.rename _ (low_inj _) d rfl
  have hg1 : g 1 = bitmap bs := (congrFun rep 1).trans hu1
  let b := opsRun setupColumn g
  have hb : Exec (opsCode setupColumn) g b 11 := opsCode_exec ..
  have he := Exec.seq hd hg
  have keep (j : Fin 26) (hw : j ∉ (Code.seq (opsCode readGroup) (LabelBitmapMachine.code.rename (low (by decide)))).writes) := he.frame j hw
  have repT : Represents bs T := by simpa [sortRows] using hrep
  obtain ⟨v,l,hv,hl,hv13⟩ := PredecessorColumnMachine.loop_exec a rev (sortRows I) (by simpa [sortRows] using hI)
    M (fun j hj => colBound j ((mem_sort _).mp hj)) bs T repT ∅ (b ∘ low (by decide))
    (by simpa [b,setupColumn,opsRun,Op.apply,low,Function.comp_apply] using (keep 23 (by decide)).trans hin.rows)
    (by simpa [b,setupColumn,opsRun,Op.apply,low,Function.comp_apply,rowData] using (keep 21 (by decide)).trans hin.indices)
    (by simp [b,setupColumn,opsRun,Op.apply,low,Function.comp_apply,hg1])
    (by simpa [b,setupColumn,opsRun,Op.apply,low,Function.comp_apply] using (keep 22 (by decide)).trans hin.cols)
    (by simpa [b,setupColumn,opsRun,Op.apply,low,Function.comp_apply,WitnessIndexMask.blank] using (keep 20 (by decide)).trans hin.zeroRow)
  obtain ⟨out,ho,hr⟩ := hv.rename _ (low_inj _) b rfl
  refine ⟨out,_,Exec.seq hd (Exec.seq hg (Exec.seq hb ho)),?_,?_,?_⟩
  · simp only [sortRows,length_sort] at hc hl; unfold columnCost; omega
  · exact (ho.frame 19 (by decide)).trans ((hb.frame 19 (by decide)).trans ((hg.frame 19 (by decide)).trans
      (by simp [d,readGroup,opsRun,Op.apply,h19,Data.right])))
  · simpa [sortRows] using (congrFun hr 13).trans hv13

def cells (a : Incidences.Array G) (I : Finset ℕ) (rev : Bool) (M : ℕ) (T : ℕ → Finset ℕ) :
    List Bool → ℕ → List Data
  | [],_ => []
  | b::bs,y => (if b then bitmap (WitnessIndexMask.bits M (PredecessorColumnMachine.parents a rev (T y) I))
    else Data.unary M) :: cells a I rev M T bs (y+1)

def consume : List (Op 26) := [.left 16 18,.right 18 18]
def choose : Code 26 := .branch 16 (.op (.copy 13 20)) column
def body : Code 26 := .seq (opsCode consume) (.seq choose (.op (.pair 17 13 17)))
def loop : Code 26 := .loop 18 body

theorem loop_exec (a : Incidences.Array G) (I : Finset ℕ) (hI : I⊆a.allSlots) (rev : Bool)
    (M : ℕ) (colBound : ∀ j∈I, a.code (!rev) j<M) (T : ℕ → Finset ℕ)
    (rowBound : ∀ y, ∀ x∈T y, x≤(n+a.edges.length+1)^2) (r : ℕ) (sizes : ∀ y, (T y).card≤r)
    (bs : List Bool) (start : ℕ) (acc : List Data) (s : Store 26) (hin : Inputs a I rev M s)
    (h17 : s 17 = Data.list acc) (h18 : s 18 = bitmap bs)
    (h19 : s 19 = Data.list ((BitmapLabels.labels bs start).map fun y => rowData (T y))) :
    ∃ out c, Exec loop s out c ∧ c≤bs.length*(columnCost n a.edges.length r I.card+10)+1 ∧
      out 17 = Data.list ((cells a I rev M T bs start).reverse ++ acc) := by
  induction bs generalizing start acc s with
  | nil => exact ⟨s,1,Exec.loop_nil h18,by simp,by simpa [cells] using h17⟩
  | cons b bs ih =>
    let d := opsRun consume s
    have hd : Exec (opsCode consume) s d 5 := opsCode_exec ..
    have hin' : Inputs a I rev M d := ⟨(hd.frame 20 (by decide)).trans hin.zeroRow,(hd.frame 21 (by decide)).trans hin.indices,
      (hd.frame 22 (by decide)).trans hin.cols,(hd.frame 23 (by decide)).trans hin.rows⟩
    have hd16 : d 16 = Data.bit b := by simp [d,consume,opsRun,Op.apply,h18,bitmap,Data.list,Data.left]
    let val := if b then bitmap (WitnessIndexMask.bits M (PredecessorColumnMachine.parents a rev (T start) I)) else Data.unary M
    let tail := Data.list ((BitmapLabels.labels bs (start+1)).map fun y => rowData (T y))
    obtain ⟨g,c,hg,hc,h13,h19'⟩ : ∃ g c, Exec choose d g c ∧ c≤columnCost n a.edges.length r I.card+1 ∧ g 13 = val ∧ g 19 = tail := by
      cases b with
      | false =>
        have hh : Exec (.op (.copy 13 20)) d ((Op.copy (13 : Fin 26) 20).apply d) 1 := Exec.op _ _
        exact ⟨_,_,Exec.branch_nil hd16 hh,by unfold columnCost; omega,by simp [Op.apply,hin'.zeroRow,val],
          (hh.frame 19 (by decide)).trans ((hd.frame 19 (by decide)).trans (by simpa [BitmapLabels.labels,tail] using h19))⟩
      | true =>
        obtain ⟨g,c,hg,hc,hg19,hg13⟩ := column_exec a I hI rev M colBound (T start) (rowBound start) tail d hin'
          ((hd.frame 19 (by decide)).trans (by simpa [BitmapLabels.labels,tail,Data.list] using h19))
        have hm : columnCost n a.edges.length (T start).card I.card ≤ columnCost n a.edges.length r I.card := by
          unfold columnCost; gcongr; exact sizes start
        exact ⟨g,_,Exec.branch_pair hd16 hg,by omega,hg13,hg19⟩
    let f := (Op.pair (17 : Fin 26) 13 17).apply g
    have hf : Exec (.op (.pair 17 13 17)) g f 1 := Exec.op _ _
    have he : Exec body s f (1+5+(1+c+1)) := Exec.seq hd (Exec.seq hg hf)
    have hing : Inputs a I rev M f := ⟨(he.frame 20 (by decide)).trans hin.zeroRow,(he.frame 21 (by decide)).trans hin.indices,
      (he.frame 22 (by decide)).trans hin.cols,(he.frame 23 (by decide)).trans hin.rows⟩
    have hg17 := (hg.frame 17 (by decide)).trans ((hd.frame 17 (by decide)).trans h17)
    obtain ⟨out,v,ho,hv,hout⟩ := ih (start+1) (val::acc) f hing (by simp [f,Op.apply,h13,hg17,Data.list])
      ((hf.frame 18 (by decide)).trans ((hg.frame 18 (by decide)).trans (by simp [d,consume,opsRun,Op.apply,h18,bitmap,Data.list,Data.right])))
      ((hf.frame 19 (by decide)).trans h19')
    refine ⟨out,_,Exec.loop_pair h18 he ho,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul bs.length]; omega
    · simpa [cells,val] using hout

end OptimalSorting.PrecedenceMatrixMachine
