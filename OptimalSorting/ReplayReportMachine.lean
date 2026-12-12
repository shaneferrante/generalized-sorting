import OptimalSorting.CanonicalReplayMachine

namespace OptimalSorting.ReplayReportMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine SearchProgram.Layout TraversalStepMachine
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤48) : Fin r → Fin 48 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤48) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 48 => j.val) e)

structure Inputs (a : Incidences.Array G) (R I S : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota : ℕ) (h : Hidden G)
    (s : Store 48) : Prop where
  rows : s 40 = SplitMachine.table a rev
  cols : s 41 = SplitMachine.table a (!rev)
  mask : s 42 = liveMask a R
  arcs : s 43 = SplitMachine.arcs a
  witnesses : s 44 = ReplayStepMachine.rowData I
  crossTable : s 45 = CrossTableMachine.crossTable a R I hr rev quota h
  selected : s 46 = ReplayStepMachine.rowData S
  quotaVal : s 47 = Data.unary quota

theorem Inputs.transport {a : Incidences.Array G} {R I S : Finset ℕ} {hr : R⊆a.allSlots} {rev : Bool} {quota : ℕ}
    {h : Hidden G} {s out : Store 48} (hs : Inputs a R I S hr rev quota h s) (he : ∀ j : Fin 48, 40≤j.val → out j=s j) :
    Inputs a R I S hr rev quota h out :=
  ⟨(he 40 (by decide)).trans hs.rows,(he 41 (by decide)).trans hs.cols,(he 42 (by decide)).trans hs.mask,
    (he 43 (by decide)).trans hs.arcs,(he 44 (by decide)).trans hs.witnesses,(he 45 (by decide)).trans hs.crossTable,
    (he 46 (by decide)).trans hs.selected,(he 47 (by decide)).trans hs.quotaVal⟩

def matrixSetup : List (Op 48) := [.copy 26 40,.copy 27 41,.copy 28 44,.copy 29 45]
def matrix : Code 48 := .seq (opsCode matrixSetup) (.seq (SearchOrderMachine.matrix.rename (low (by decide)))
  (.seq (opsCode [.copy 35 11,.copy 0 12]) (.seq (lengthCode.rename (low (by decide))) (.op (.copy 36 1)))))
def matrixCost (n m count : ℕ) := SearchOrderMachine.matrixCost n m count+4*(B n m+1)+25

set_option maxRecDepth 20000 in
theorem matrix_exec (a : Incidences.Array G) (R I S : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (quota : ℕ) (h : Hidden G) (s : Store 48) (hin : Inputs a R I S hr rev quota h s) :
    let p := a.layout R hr rev quota
    let known := CrossTableMachine.learned p I h
    ∃ out c M, Exec matrix s out c ∧ c≤matrixCost n a.edges.length I.card ∧ M≤B n a.edges.length+1 ∧ I.image p.col ⊆ range M ∧
      out 35 = columnsData (directedColumns (SearchPrecedence.edges M p I known)) ∧ out 36 = Data.unary M := by
  let d := opsRun matrixSetup s
  have hd : Exec (opsCode matrixSetup) s d 9 := opsCode_exec ..
  have hh : SearchOrderMachine.Inputs a R I hr rev quota h (d ∘ low (by decide)) := by
    constructor <;> simp [d,matrixSetup,opsRun,Op.apply,Function.comp_apply,low,hin.rows,hin.cols,hin.witnesses,
      ReplayStepMachine.rowData,PrecedenceMatrixMachine.rowData,hin.crossTable]
  obtain ⟨v,c,M,hv,hc,bound,hC,v11,v12,_⟩ := SearchOrderMachine.matrix_exec a R I hr hI rev quota h _ hh
  obtain ⟨g,hg,r⟩ := hv.rename _ (low_inj _) d rfl
  let b := opsRun [.copy 35 11,.copy 0 12] g
  have hb : Exec (opsCode [.copy 35 11,.copy 0 12]) g b 5 := opsCode_exec ..
  let p := a.layout R hr rev quota
  let mask := remainingBits (SearchPrecedence.restrict M (I.image p.col))
  obtain ⟨v,hv,v1,_⟩ := lengthCode_exec (mask.map Data.bit) (b ∘ low (by decide))
    (by simpa [b,opsRun,Op.apply,low,Function.comp_apply,mask,p,SparseMark.bitmap] using (congrFun r 12).trans v12)
  obtain ⟨f,hf,r'⟩ := hv.rename _ (low_inj _) b rfl
  let out := (Op.copy (36 : Fin 48) 1).apply f
  have ho : Exec (.op (.copy 36 1)) f out 1 := Exec.op _ _
  refine ⟨out,_,M,Exec.seq hd (Exec.seq hg (Exec.seq hb (Exec.seq hf ho))),?_,bound,hC,
    (ho.frame 35 (by decide)).trans ((hf.frame 35 (by decide)).trans (by simpa [b,opsRun,Op.apply] using (congrFun r 11).trans v11)),
    by simpa [out,Op.apply,mask,remainingBits_length] using (congrFun r' 1).trans v1⟩
  simp only [mask,remainingBits_length,List.length_map]
  change M≤B n a.edges.length+1 at bound
  unfold matrixCost; omega

def prepare : Code 48 := .seq (.op (.copy 6 46)) (.seq (LabelBitmapMachine.code.rename (low (by decide)))
  (.seq (opsCode [.copy 32 1,.copy 0 46]) (.seq (lengthCode.rename (low (by decide)))
    (opsCode [.copy 37 1,.copy 30 47,.copy 22 40,.copy 23 41,.copy 24 42,.copy 25 43]))))
def prepareCost (n m count : ℕ) := count*(14*B n m+16)+4*count+39

theorem prepare_exec (a : Incidences.Array G) (R I S : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (hS : S ⊆ I.image (a.code (!rev))) (quota M : ℕ) (h : Hidden G) (s : Store 48) (hin : Inputs a R I S hr rev quota h s)
    (h35 : s 35 = columnsData (directedColumns (SearchPrecedence.edges M (a.layout R hr rev quota) I (CrossTableMachine.learned (a.layout R hr rev quota) I h))))
    (h36 : s 36 = Data.unary M) :
    let known := CrossTableMachine.learned (a.layout R hr rev quota) I h
    ∃ out c, Exec prepare s out c ∧ c ≤ prepareCost n a.edges.length S.card ∧ out 37 = Data.unary S.card ∧
      ReplayStepMachine.Public a R I S hr rev quota M known (out ∘ low (by decide)) := by
  let d := (Op.copy (6 : Fin 48) 46).apply s
  have hd : Exec (.op (.copy 6 46)) s d 1 := Exec.op _ _
  have bound (y : ℕ) (hy : y∈sortRows S) : y≤B n a.edges.length := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (hS ((mem_sort _).mp hy)); exact SplitMachine.identifier_bound _ _ (mem_range.mp (hI hj))
  obtain ⟨v,c,bs,hv,hc,v1,hlen,rep⟩ := LabelBitmapMachine.code_exec (sortRows S) _ bound (d ∘ low (by decide))
    (by simpa [d,Op.apply,Function.comp_apply,low,ReplayStepMachine.rowData] using hin.selected)
  obtain ⟨g,hg,r⟩ := hv.rename _ (low_inj _) d rfl
  let b := opsRun [.copy 32 1,.copy 0 46] g
  have hb : Exec (opsCode [.copy 32 1,.copy 0 46]) g b 5 := opsCode_exec ..
  have g46 := ((Exec.seq hd hg).frame 46 (by decide)).trans hin.selected
  obtain ⟨v,hv,v1',_⟩ := lengthCode_exec ((sortRows S).map Data.unary) (b ∘ low (by decide))
    (by simp [b,opsRun,Op.apply,Function.comp_apply,low,g46,ReplayStepMachine.rowData])
  obtain ⟨f,hf,r'⟩ := hv.rename _ (low_inj _) b rfl
  have f1 : f 1 = Data.unary S.card := by simpa [sortRows] using (congrFun r' 1).trans v1'
  let ops : List (Op 48) := [.copy 37 1,.copy 30 47,.copy 22 40,.copy 23 41,.copy 24 42,.copy 25 43]
  let out := opsRun ops f
  have ho : Exec (opsCode ops) f out 13 := opsCode_exec ..
  have he := Exec.seq hd (Exec.seq hg (Exec.seq hb hf))
  have save : ∀ j : Fin 48, 40≤j.val → j ∉ ((Code.op (.copy 6 46)).seq
    ((LabelBitmapMachine.code.rename (low (by decide))).seq ((opsCode [.copy 32 1,.copy 0 46]).seq (lengthCode.rename (low (by decide)))))).writes := by decide
  have fp := hin.transport (fun j hj => he.frame j (save j hj))
  have eb : Exec prepare s out _ := Exec.seq hd (Exec.seq hg (Exec.seq hb (Exec.seq hf ho)))
  have oh : MaskAt (out 32) S (B n a.edges.length) := ⟨bs,(ho.frame 32 (by decide)).trans ((hf.frame 32 (by decide)).trans
    (by simpa [b,opsRun,Op.apply] using (congrFun r 1).trans v1)),hlen,by simpa [sortRows] using rep⟩
  refine ⟨out,_,eb,?_,by simp [out,ops,opsRun,Op.apply,f1],⟨⟨?_,?_,?_,?_⟩,?_,oh,(eb.frame 35 (by decide)).trans h35,(eb.frame 36 (by decide)).trans h36⟩⟩
  · simp only [sortRows,length_sort,List.length_map] at hc ⊢; unfold prepareCost; omega
  all_goals simp [out,ops,opsRun,Op.apply,Function.comp_apply,low,ReplayStepMachine.low,fp.rows,fp.cols,fp.mask,fp.arcs,fp.quotaVal]

def code : Block 48 := .seq (.base (.pure matrix)) (.seq (.base (.pure prepare)) (.seq
  (CanonicalReplayMachine.code.rename (low (by decide))) (.base (.pure (.op (.pair 39 46 39))))))

def callBudget (n m count quota : ℕ) := matrixCost n m count+prepareCost n m count+
  CanonicalReplayMachine.budget n m quota (B n m+1) count+4

def reportData (S : Finset ℕ) (labels : List (Finset ℕ)) :=
  Data.pair (ReplayStepMachine.rowData S) (Data.list (labels.map ReplayStepMachine.rowData))

set_option maxRecDepth 30000 in
private theorem matrix_keeps : ∀ j : Fin 48, 40≤j.val → j∉matrix.writes := by decide

set_option maxRecDepth 30000 in
theorem code_exec (a : Incidences.Array G) (R I S : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (hS : S ⊆ I.image (a.code (!rev))) (quota : ℕ) (h : Hidden G)
    (s : Store 48) (hin : Inputs a R I S hr rev quota h s) (tape : ℕ → Fin 2) (i q : ℕ) :
    let p := a.layout R hr rev quota
    let z := CanonicalReplay.trace p h (CrossTableMachine.learned p I h) I S S.card ∅ ∅
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 code s i q out i (q+z.2) c ∧
      c≤callBudget n a.edges.length I.card quota ∧ out 39 = reportData S z.1 := by
  obtain ⟨d,c,M,hd,hc,bound,hC,d35,d36⟩ := matrix_exec a R I S hr hI rev quota h s hin
  have ds := hin.transport (fun j hj => hd.frame j (matrix_keeps j hj))
  obtain ⟨g,l,hg,hl,g37,gp⟩ := prepare_exec a R I S hr hI rev hS quota M h d ds d35 d36
  obtain ⟨u,k,hu,hk,u39⟩ := CanonicalReplayMachine.code_exec a R I S hr rev quota M S.card _ bound hC (hS.trans hC) h _ gp g37 tape i q
  obtain ⟨f,hf,r⟩ := hu.rename _ (low_inj _) g rfl
  let out := (Op.pair (39 : Fin 48) 46 39).apply f
  have ho : Exec (.op (.pair 39 46 39)) f out 1 := Exec.op _ _
  have hcard : S.card≤I.card := (card_le_card hS).trans card_image_le
  have hm : CanonicalReplayMachine.budget n a.edges.length quota M S.card ≤
      CanonicalReplayMachine.budget n a.edges.length quota (B n a.edges.length+1) I.card := by
    unfold CanonicalReplayMachine.budget CanonicalReplayMachine.unitCost CanonicalPickMachine.budget; gcongr
  have hp : prepareCost n a.edges.length S.card ≤ prepareCost n a.edges.length I.card := by unfold prepareCost; gcongr
  have f46 := (hf.frame 46 (by decide)).trans ((hg.frame 46 (by decide)).trans ds.selected)
  exact ⟨out,_,BlockExec.seq (.base (.pure hd i)) (BlockExec.seq (.base (.pure hg i)) (BlockExec.seq hf (.base (.pure ho i)))),
    by unfold callBudget; omega,by simpa [out,Op.apply,reportData,f46] using (congrFun r 39).trans u39⟩

end OptimalSorting.ReplayReportMachine
