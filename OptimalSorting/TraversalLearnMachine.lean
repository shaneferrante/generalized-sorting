import OptimalSorting.TraversalStepMachine

namespace OptimalSorting.TraversalStepMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine SparseMark SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

/-- The row scanner returns the sorted good rows in register 20, also used
as the layer label in a canonical replay. -/
def scanSetup : List (Op 34) := [.copy 14 22,.copy 15 23,.copy 16 24,.copy 17 25,.copy 11 26,.copy 18 9]
def scan : Block 34 := .seq (.base (.pure (opsCode scanSetup))) (RowScanMachine.scan.rename (low (by decide)))

theorem scan_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool)
    (h : Hidden G) (quota y : ℕ) (U : Finset ℕ) (hU : U⊆a.neighbors R rev y)
    (s : Store 34) (hin : Tables a R rev s) (hy : s 26 = Data.unary y) (h9 : s 9 = Data.list ((sortRows U).map Data.unary))
    (tape : ℕ → Fin 2) (i q : ℕ) :
    let good := U ∩ ((a.layout R hr rev quota).truth h).good y
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 scan s i q out i (q+U.card) c ∧
      c ≤ RowScanMachine.budget n a.edges.length a.edges.length+14 ∧ out 20 = Data.list ((sortRows good).map Data.unary) := by
  let d := opsRun scanSetup s
  have hd : Exec (opsCode scanSetup) s d 13 := opsCode_exec ..
  have hi : RowScanMachine.Tables a R rev y (d ∘ low (by decide)) := by
    constructor <;> simp [d,scanSetup,opsRun,Op.apply,Function.comp_apply,low,hin.cols,hin.rows,hin.live,hin.arcs,hy]
  obtain ⟨u,c,hu,hc,u20⟩ := RowScanMachine.scan_exec a R hr rev h y (sortRows U) _ hi
    (by simp [d,scanSetup,opsRun,Op.apply,Function.comp_apply,low,h9]) tape i q
  rw [RowScanMachine.request_count _ _ hr rev quota y U hU] at hu
  rw [RowScanMachine.sorted_hits _ _ hr rev quota y h U] at u20
  obtain ⟨out,ho,r⟩ := hu.rename _ (low_inj _) d rfl
  have hlen := (card_le_card hU).trans (UntouchedRowsMachine.row_count _ _ hr _ _)
  simp only [sortRows,length_sort] at hc
  have hm : RowScanMachine.budget n a.edges.length U.card ≤ RowScanMachine.budget n a.edges.length a.edges.length := by
    unfold RowScanMachine.budget; gcongr
  exact ⟨out,_,BlockExec.seq (.base (.pure hd i)) ho,by omega,(congrFun r 20).trans u20⟩

def touch : Code 34 := .seq (opsCode [.copy 1 27,.copy 6 20,.clear 2,.pair 2 2 2]) (.seq
  (WitnessIndexMask.loop.rename (low (by decide))) (.op (.copy 27 1)))
def mark : Code 34 := .seq (opsCode [.copy 0 26,.copy 1 28,.clear 2,.pair 2 2 2]) (.seq
  (writeCode.rename (low (by decide))) (.op (.copy 28 1)))

theorem touch_exec (T good : Finset ℕ) (limit : ℕ) (hbound : ∀ u∈good, u≤limit) (s : Store 34)
    (hT : MaskAt (s 27) T limit) (hgood : s 20 = Data.list ((sortRows good).map Data.unary)) :
    ∃ out c, Exec touch s out c ∧ c ≤ good.card*(14*limit+16)+13 ∧ MaskAt (out 27) (T∪good) limit := by
  obtain ⟨bs,hbs,hlen,rep⟩ := hT
  let d := opsRun [.copy 1 27,.copy 6 20,.clear 2,.pair 2 2 2] s
  have hd : Exec (opsCode [.copy 1 27,.copy 6 20,.clear 2,.pair 2 2 2]) s d 9 := opsCode_exec ..
  obtain ⟨v,c,bt,hv,hc,v1,ls,hr⟩ := LabelBitmapMachine.loop_exec (sortRows good) limit (fun u hu => hbound u ((mem_sort _).mp hu))
    bs T rep hlen (d ∘ low (by decide)) (by simp [d,opsRun,Op.apply,Function.comp_apply,low,hbs]) rfl
    (by simp [d,opsRun,Op.apply,Function.comp_apply,low,hgood])
  obtain ⟨g,hg,r⟩ := hv.rename _ (low_inj _) d rfl
  simp only [sortRows,length_sort] at hc
  exact ⟨_,_,Exec.seq hd (Exec.seq hg (Exec.op (.copy 27 1) g)),by omega,
    bt,by simpa [Op.apply] using (congrFun r 1).trans v1,ls,by simpa [sortRows] using hr⟩

theorem mark_exec (A : Finset ℕ) (limit y : ℕ) (bound : y≤limit) (s : Store 34) (hA : MaskAt (s 28) A limit)
    (hy : s 26 = Data.unary y) :
    ∃ out, Exec mark s out (14*y+21) ∧ MaskAt (out 28) (insert y A) limit := by
  obtain ⟨bs,hbs,hlen,rep⟩ := hA
  let d := opsRun [.copy 0 26,.copy 1 28,.clear 2,.pair 2 2 2] s
  have hd : Exec (opsCode [.copy 0 26,.copy 1 28,.clear 2,.pair 2 2 2]) s d 9 := opsCode_exec ..
  obtain ⟨v,hv,v1⟩ := write_exec y bs (d ∘ low (by decide)) (by simp [d,opsRun,Op.apply,Function.comp_apply,low,hy])
    (by simp [d,opsRun,Op.apply,Function.comp_apply,low,hbs]) rfl
  obtain ⟨g,hg,r⟩ := hv.rename _ (low_inj _) d rfl
  refine ⟨(Op.copy (28 : Fin 34) 1).apply g,?_,set y bs,by simpa [Op.apply] using (congrFun r 1).trans v1,by simp [set_length,bound,hlen],
    WitnessFilterMachine.rep_set _ _ rep _⟩
  convert Exec.seq hd (Exec.seq hg (Exec.op (.copy 28 1) g)) using 1; omega

def learn : Block 34 := .seq scan (.base (.pure (.seq touch mark)))
def learnCost (n m : ℕ) := RowScanMachine.budget n m m + m*(14*B n m+16)+14*B n m+50

theorem learn_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool)
    (h : Hidden G) (quota y : ℕ) (A T U : Finset ℕ) (hU : U⊆a.neighbors R rev y)
    (s : Store 34) (hin : Tables a R rev s) (hy : s 26 = Data.unary y) (bound : y≤B n a.edges.length)
    (hT : MaskAt (s 27) T (B n a.edges.length)) (hA : MaskAt (s 28) A (B n a.edges.length))
    (h9 : s 9 = Data.list ((sortRows U).map Data.unary)) (tape : ℕ → Fin 2) (i q : ℕ) :
    let good := U ∩ ((a.layout R hr rev quota).truth h).good y
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 learn s i q out i (q+U.card) c ∧
      c ≤ learnCost n a.edges.length ∧ out 20 = Data.list ((sortRows good).map Data.unary) ∧
      MaskAt (out 27) (T∪good) (B n a.edges.length) ∧ MaskAt (out 28) (insert y A) (B n a.edges.length) := by
  let good := U ∩ ((a.layout R hr rev quota).truth h).good y
  obtain ⟨d,c,hd,hc,d20⟩ := scan_exec a R hr rev h quota y U hU s hin hy h9 tape i q
  obtain ⟨g,l,hg,hl,g27⟩ := touch_exec T good _ (fun u hu => UntouchedRowsMachine.row_bound a R hr rev y u (hU (mem_inter.mp hu).1))
    d (hd.frame 27 (by decide) ▸ hT) d20
  obtain ⟨out,ho,hout⟩ := mark_exec A _ y bound g ((hg.frame 28 (by decide)).trans (hd.frame 28 (by decide)) ▸ hA)
    ((hg.frame 26 (by decide)).trans ((hd.frame 26 (by decide)).trans hy))
  have hcard := (card_le_card ((inter_subset_left : good⊆U).trans hU)).trans (UntouchedRowsMachine.row_count _ _ hr rev y)
  have hm := Nat.mul_le_mul_right (14*B n a.edges.length+16) hcard
  change l ≤ good.card*(14*B n a.edges.length+16)+13 at hl
  change good.card*(14*B n a.edges.length+16) ≤ _ at hm
  exact ⟨out,_,BlockExec.seq hd (.base (.pure (Exec.seq hg ho) i)),by unfold learnCost; omega,
    (ho.frame 20 (by decide)).trans ((hg.frame 20 (by decide)).trans d20),ho.frame 27 (by decide) ▸ g27,hout⟩

end OptimalSorting.TraversalStepMachine
