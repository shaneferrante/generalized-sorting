import OptimalSorting.WitnessIndexMask
import OptimalSorting.RowScanRAM

namespace OptimalSorting.CrossTableMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open CellScanMachine PhysicalCellMachine SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (hr : r≤34) : Fin r → Fin 34 := Fin.castLE hr
theorem low_inj {r : ℕ} (hr : r≤34) : Function.Injective (low hr) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 34 => j.val) e)

/-- Registers 22 and 23 hold the split row and column identifiers, 24 the
active mask, 25 the physical arcs, and 26 the sorted witness indices. -/
structure Inputs (a : Incidences.Array G) (R I : Finset ℕ) (rev : Bool) (s : Store 34) : Prop where
  rows : s 22 = SplitMachine.table a rev
  cols : s 23 = SplitMachine.table a (!rev)
  mask : s 24 = liveMask a R
  arcs : s 25 = SplitMachine.arcs a
  indices : s 26 = Data.list ((sortRows I).map Data.unary)

def maskCode : Code 34 := .seq (opsCode [.copy 0 22,.copy 6 26]) (.seq (WitnessIndexMask.code.rename (low (by decide))) (.op (.copy 27 1)))
def project (src dst : Fin 34) : Code 34 := .seq (opsCode [.copy 6 src,.copy 7 27])
  (.seq (ActiveColumnsMachine.code.rename (low (by decide))) (.op (.copy dst 9)))
def coordinates : Code 34 := .seq maskCode (.seq (project 22 28) (project 23 29))
def prepBudget (n m count : ℕ) := WitnessIndexMask.budget m count+2*ActiveColumnsMachine.budget n m+26

theorem mask_exec (a : Incidences.Array G) (I : Finset ℕ) (hI : I⊆a.allSlots) (rev : Bool) (s : Store 34)
    (h22 : s 22 = SplitMachine.table a rev) (h26 : s 26 = Data.list ((sortRows I).map Data.unary)) :
    ∃ out c, Exec maskCode s out c ∧ c≤WitnessIndexMask.budget a.edges.length I.card+8 ∧ out 27 = liveMask a I := by
  let d := opsRun [.copy 0 22,.copy 6 26] s
  have hd : Exec (opsCode [.copy 0 22,.copy 6 26]) s d 5 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,h1⟩ := WitnessIndexMask.code_exec a I hI (d ∘ low (by decide)) rev
    (by simp [d,opsRun,Op.apply,Function.comp_apply,low,h22]) (by simp [d,opsRun,Op.apply,Function.comp_apply,low,h26])
  obtain ⟨g,hg,rep⟩ := hu.rename _ (low_inj _) d rfl
  exact ⟨_,_,Exec.seq hd (Exec.seq hg (Exec.op (.copy 27 1) g)),by omega,by simpa [Op.apply] using (congrFun rep 1).trans h1⟩

theorem project_exec (a : Incidences.Array G) (I : Finset ℕ) (hI : I⊆a.allSlots) (side : Bool) (src dst : Fin 34)
    (s : Store 34) (hs : s src = SplitMachine.table a side) (hm : s 27 = liveMask a I) :
    ∃ out c, Exec (project src dst) s out c ∧ c≤ActiveColumnsMachine.budget n a.edges.length+8 ∧
      out dst = Data.list ((sortRows (I.image (a.code side))).map Data.unary) := by
  let d := opsRun [.copy 6 src,.copy 7 27] s
  have hd : Exec (opsCode [.copy 6 src,.copy 7 27]) s d 5 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,h9⟩ := ActiveColumnsMachine.code_exec a I hI (!side) (d ∘ low (by decide))
    (by simp [d,opsRun,Op.apply,Function.comp_apply,low,hs]) (by simp [d,opsRun,Op.apply,Function.comp_apply,low,hm])
  obtain ⟨g,hg,rep⟩ := hu.rename _ (low_inj _) d rfl
  exact ⟨_,_,Exec.seq hd (Exec.seq hg (Exec.op (.copy dst 9) g)),by omega,by simpa [Array.columns,Op.apply] using (congrFun rep 9).trans h9⟩

theorem coordinates_exec (a : Incidences.Array G) (R I : Finset ℕ) (hI : I⊆a.allSlots) (rev : Bool)
    (s : Store 34) (hin : Inputs a R I rev s) :
    ∃ out c, Exec coordinates s out c ∧ c≤prepBudget n a.edges.length I.card ∧
      out 28 = Data.list ((sortRows (I.image (a.code rev))).map Data.unary) ∧
      out 29 = Data.list ((sortRows (I.image (a.code (!rev)))).map Data.unary) := by
  obtain ⟨d,c,hd,hc,hd27⟩ := mask_exec a I hI rev s hin.rows hin.indices
  obtain ⟨g,v,hg,hv,hg28⟩ := project_exec a I hI rev 22 28 d ((hd.frame 22 (by decide)).trans hin.rows) hd27
  obtain ⟨out,u,ho,hu,h29⟩ := project_exec a I hI (!rev) 23 29 g
    ((hg.frame 23 (by decide)).trans ((hd.frame 23 (by decide)).trans hin.cols)) ((hg.frame 27 (by decide)).trans hd27)
  exact ⟨out,_,Exec.seq hd (Exec.seq hg ho),by unfold prepBudget; omega,(ho.frame 28 (by decide)).trans hg28,h29⟩

theorem row_requests (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota y : ℕ) (U : Finset ℕ) :
    RowScanMachine.requests a R hr rev y (sortRows U) = (U ∩ a.neighbors R rev y).card := by
  let test := fun x => (a.physical R hr rev x y).isSome
  let rows := (sortRows U).filter test
  have he : rows.toFinset = U ∩ a.neighbors R rev y := by
    ext x
    have h := (a.layout R hr rev quota).present x y
    simpa [rows,test,sortRows] using and_congr_right (fun (_ : x∈U) => h)
  have hn : rows.Nodup := (Finset.sort_nodup (· ≤ ·) U).filter test
  rw [← he,List.toFinset_card_of_nodup hn]
  exact List.countP_eq_length_filter

def read : List (Op 34) := [.copy 14 22,.copy 15 23,.copy 16 24,.copy 17 25,.left 11 30,.right 30 30,.copy 18 28]
def body : Block 34 := .seq (.base (.pure (opsCode read))) (.seq (RowScanMachine.scan.rename (low (by decide)))
  (.base (.pure (.op (.pair 31 20 31)))))
def loop : Block 34 := .loop 30 body
def restoreRegs : Fin 5 → Fin 34 := ![0,32,1,31,2]
theorem restore_inj : Function.Injective restoreRegs := by decide
def assemble : Code 34 := .seq (restoreLoop.rename restoreRegs) (.op (.pair 32 29 32))
def code : Block 34 := .seq (.base (.pure coordinates)) (.seq (.base (.pure (opsCode [.copy 30 29,.clear 31,.clear 32])))
  (.seq loop (.base (.pure assemble))))

def goodRows (a : Incidences.Array G) (R U : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota : ℕ) (h : Hidden G) (y : ℕ) :=
  Data.list ((sortRows (U ∩ ((a.layout R hr rev quota).truth h).good y)).map Data.unary)

def oneCost (n m rows : ℕ) := RowScanMachine.budget n m rows+19
def budget (n m count : ℕ) := prepBudget n m count+count*(oneCost n m count+6)+18

theorem loop_exec (a : Incidences.Array G) (R I U : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota : ℕ)
    (h : Hidden G) (ys : List ℕ) (acc : List Data) (s : Store 34) (hin : Inputs a R I rev s)
    (h28 : s 28 = Data.list ((sortRows U).map Data.unary)) (h30 : s 30 = Data.list (ys.map Data.unary))
    (h31 : s 31 = Data.list acc) (tape : ℕ → Fin 2) (i q : ℕ) :
    let p := a.layout R hr rev quota
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 loop s i q out i
      (q+p.crossCost U ys) c ∧ c ≤ ys.length*oneCost n a.edges.length U.card+1 ∧
      out 31 = Data.list ((ys.map (goodRows a R U hr rev quota h)).reverse ++ acc) := by
  induction ys generalizing acc s q with
  | nil => exact ⟨s,1,BlockExec.loop_nil h30,by simp,by simpa using h31⟩
  | cons y ys ih =>
    let d := opsRun read s
    have hd : Exec (opsCode read) s d 15 := opsCode_exec ..
    have hh : RowScanMachine.Tables a R rev y (d ∘ low (by decide)) := by
      constructor
      · simpa [d,read,opsRun,Op.apply,Function.comp_apply,low] using hin.rows
      · simpa [d,read,opsRun,Op.apply,Function.comp_apply,low] using hin.cols
      · simpa [d,read,opsRun,Op.apply,Function.comp_apply,low] using hin.mask
      · simpa [d,read,opsRun,Op.apply,Function.comp_apply,low] using hin.arcs
      · simp [d,read,opsRun,Op.apply,Function.comp_apply,low,h30,Data.list,Data.left]
    obtain ⟨u,c,hu,hc,h20⟩ := RowScanMachine.scan_exec a R hr rev h y (sortRows U) _ hh
      (by simp [d,read,opsRun,Op.apply,Function.comp_apply,low,h28]) tape i q
    rw [row_requests a R hr rev quota y U] at hu
    rw [RowScanMachine.sorted_hits a R hr rev quota] at h20
    obtain ⟨b,hb,rep⟩ := hu.rename _ (low_inj _) d rfl
    let g := (Op.pair (31 : Fin 34) 20 31).apply b
    have hg : Exec (.op (.pair 31 20 31)) b g 1 := Exec.op _ _
    have he := BlockExec.seq (.base (.pure hd i)) (BlockExec.seq hb (.base (.pure hg i)))
    have hb31 := (hb.frame 31 (by decide)).trans ((hd.frame 31 (by decide)).trans h31)
    have hb20 : b 20 = goodRows a R U hr rev quota h y := (congrFun rep 20).trans h20
    have hg31 : g 31 = Data.list (goodRows a R U hr rev quota h y :: acc) := by simp [g,Op.apply,Data.list,hb31,hb20]
    have keep (j : Fin 34) (hw : j ∉ body.writes) := he.frame j hw
    have hin' : Inputs a R I rev g := ⟨(keep 22 (by decide)).trans hin.rows,(keep 23 (by decide)).trans hin.cols,
      (keep 24 (by decide)).trans hin.mask,(keep 25 (by decide)).trans hin.arcs,(keep 26 (by decide)).trans hin.indices⟩
    obtain ⟨out,v,ho,hv,hout⟩ := ih _ g hin' ((keep 28 (by decide)).trans h28)
      ((hg.frame 30 (by decide)).trans ((hb.frame 30 (by decide)).trans (by simp [d,read,opsRun,Op.apply,h30,Data.list,Data.right]))) hg31 _
    have hh := BlockExec.loop_pair (r := (30 : Fin 34)) (show s 30 = .pair (Data.unary y) (Data.list (ys.map Data.unary)) from h30) he ho
    refine ⟨out,1+(1+15+(1+c+1))+v,?_,?_,by simpa using hout⟩
    · simpa only [crossCost,Array.layout,List.map_cons,List.sum_cons,Nat.add_assoc] using hh
    · simp only [sortRows,length_sort] at hc; simp only [oneCost,List.length_cons,Nat.succ_mul] at hv ⊢; omega

def crossTable (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota : ℕ) (h : Hidden G) :=
  let ys := sortRows (I.image (a.code (!rev)))
  Data.pair (Data.list (ys.map Data.unary)) (Data.list (ys.map (goodRows a R (I.image (a.code rev)) hr rev quota h)))

theorem code_exec (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (quota : ℕ) (h : Hidden G) (s : Store 34) (hin : Inputs a R I rev s)
    (tape : ℕ → Fin 2) (i q : ℕ) :
    let p := a.layout R hr rev quota
    let U := I.image p.row
    let ys := sortRows (I.image p.col)
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 code s i q out i (q+p.crossCost U ys) c ∧
      c ≤ budget n a.edges.length I.card ∧ out 32 = crossTable a R I hr rev quota h := by
  let U := I.image (a.code rev)
  let Y := I.image (a.code (!rev))
  let ys := sortRows Y
  let values := ys.map (goodRows a R U hr rev quota h)
  obtain ⟨d,c,hd,hc,hd28,hd29⟩ := coordinates_exec a R I hI rev s hin
  let g := opsRun [.copy 30 29,.clear 31,.clear 32] d
  have hg : Exec (opsCode [.copy 30 29,.clear 31,.clear 32]) d g 7 := opsCode_exec ..
  have he := Exec.seq hd hg
  have hin' : Inputs a R I rev g := ⟨(he.frame 22 (by decide)).trans hin.rows,(he.frame 23 (by decide)).trans hin.cols,
    (he.frame 24 (by decide)).trans hin.mask,(he.frame 25 (by decide)).trans hin.arcs,(he.frame 26 (by decide)).trans hin.indices⟩
  obtain ⟨b,v,hb,hv,hb31⟩ := loop_exec a R I U hr rev quota h ys [] g hin' ((hg.frame 28 (by decide)).trans hd28)
    (by simpa [g,opsRun,Op.apply,ys,Y] using hd29) rfl tape i q
  have hb29 := (hb.frame 29 (by decide)).trans ((hg.frame 29 (by decide)).trans hd29)
  obtain ⟨u,hu,_,hu1,_,_⟩ := restoreLoop_exec values.reverse [] (b ∘ restoreRegs)
    (by simpa [restoreRegs,values,Function.comp_apply] using hb31)
    (by simpa [restoreRegs,Function.comp_apply,Data.list] using (hb.frame 32 (by decide)).trans (show g 32 = .nil from rfl))
  obtain ⟨f,hf,rep⟩ := hu.rename _ restore_inj b rfl
  let out := (Op.pair (32 : Fin 34) 29 32).apply f
  have hout : Exec (.op (.pair 32 29 32)) f out 1 := Exec.op _ _
  have hf32 : f 32 = Data.list values := by simpa using (congrFun rep 1).trans hu1
  have hf29 := (hf.frame 29 (by decide)).trans hb29
  have keyBound : Y.card ≤ I.card := card_image_le
  have rowBound : U.card ≤ I.card := card_image_le
  have hv' : v≤I.card*oneCost n a.edges.length I.card+1 := by
    apply hv.trans
    simp only [ys,sortRows,length_sort]
    unfold oneCost RowScanMachine.budget; gcongr
  refine ⟨out,_,BlockExec.seq (.base (.pure hd i)) (BlockExec.seq (.base (.pure hg i))
    (BlockExec.seq hb (.base (.pure (Exec.seq hf hout) i)))),?_,?_⟩
  · simp only [List.length_reverse,values,List.length_map,ys,sortRows,length_sort]
    unfold budget; rw [Nat.mul_add]; omega
  · simp [out,Op.apply,hf29,hf32,crossTable,values,ys,U,Y]

end OptimalSorting.CrossTableMachine
