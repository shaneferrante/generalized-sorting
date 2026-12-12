import OptimalSorting.SeedMarkMachine

namespace OptimalSorting.SeedColumnMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine CellScanMachine SeedMarkMachine
variable {n : ℕ} {G : Graph n}

structure Inputs (a : Incidences.Array G) (R : Finset ℕ) (y : ℕ) (s : Store 26) : Prop where
  rows : s 18 = SplitMachine.table a false
  cols : s 19 = SplitMachine.table a true
  mask : s 20 = liveMask a R
  arcs : s 21 = SplitMachine.arcs a
  key : s 22 = Data.unary y

def clearCount : Code 26 := opsCode [.clear 16,.clear 17]
def anchor : Block 26 := .seq (.base (.pure (loadColumn 21))) (.seq (.base (.pure clearCount)) TallyMachine.body)
def eraseMarks : Code 26 := .seq dropColumn (.seq (loadColumn 18) markLoop)
def code : Block 26 := .seq anchor (.branch 16 (.base (.pure .skip)) (.base (.pure eraseMarks)))

def anchorCost (n m D : ℕ) := ColumnTableMachine.budget n m + 4*D+2*n+60
def budget (n m D l : ℕ) := anchorCost n m D + DropKeyMachine.budget n m +
  ColumnTableMachine.budget n m+l*markCost n m D+30

theorem anchor_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (quota y : ℕ)
    (z : Fin a.width) (zs : List (Fin a.width)) (h : Hidden G) (s : Store 26) (hin : Inputs a R y s)
    (h14 : s 14 = Data.list ((z::zs).map fun j => Data.unary j.val)) (tape : ℕ → Fin 2) (i q : ℕ) :
    let slots := a.columnSlot R hr false quota y
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13
      anchor s i q out i (q+if (slots z).isSome then 1 else 0) c ∧
      c ≤ anchorCost n a.edges.length a.width ∧ out 16 = Data.bit (Mask.bad h slots z) ∧
      out 14 = Data.list (zs.map fun j => Data.unary j.val) := by
  let slots := a.columnSlot R hr false quota y
  let cells := ColumnTableMachine.columnValues a R false y (atSlot a)
  obtain ⟨f,v,hf,hv,h15⟩ := load_exec a R y (atSlot a) 21 s hin.cols hin.mask hin.key (hin.arcs.trans (payload a).symm)
  let b := opsRun [.clear 16,.clear 17] f
  have hb : Exec clearCount f b 5 := opsCode_exec .. 
  obtain ⟨d,hd,h12,tail⟩ := TallyMachine.fetch_exec cells z.val (zs.map Fin.val) b
    ((hb.frame 14 (by decide)).trans ((hf.frame 14 (by decide)).trans (by simpa [List.map_map,Function.comp_def] using h14)))
    ((hb.frame 15 (by decide)).trans h15)
  have hd12 := h12.trans (ColumnTableMachine.physical_offset a R hr false quota y z)
  obtain ⟨u,c,hu,hc,hu2⟩ := ask_slot_exec (slots z) (d ∘ TallyMachine.low (by decide)) hd12 h tape i q
  obtain ⟨g,hg,rep⟩ := hu.rename _ (TallyMachine.low_inj _) d rfl
  obtain ⟨out,l,ho,hl,ho16⟩ := TallyMachine.bump_exec slots z h g 0
    ((hg.frame 12 (by decide)).trans hd12) ((congrFun rep 2).trans hu2)
    ((hg.frame 16 (by decide)).trans ((hd.frame 16 (by decide)).trans rfl))
    ((hg.frame 17 (by decide)).trans ((hd.frame 17 (by decide)).trans rfl))
  refine ⟨out,_,BlockExec.seq (.base (.pure hf i)) (BlockExec.seq (.base (.pure hb i))
    (BlockExec.seq (.base (.pure hd i)) (BlockExec.seq hg (.base (.pure ho i))))),?_,?_,?_⟩
  · unfold anchorCost; have := z.isLt; omega
  · cases hz : Mask.bad h slots z <;> simpa [slots,Data.bit,hz,← show a.columnSlot R hr false quota y = slots from rfl] using ho16
  · exact (ho.frame 14 (by decide)).trans ((hg.frame 14 (by decide)).trans (by simpa [List.map_map,Function.comp_def] using tail))

theorem erase_exec (a : Incidences.Array G) (R S : Finset ℕ) (y : ℕ) (zs : List (Fin a.width))
    (s : Store 26) (hin : Inputs a R y s) (h14 : s 14 = Data.list (zs.map fun z => Data.unary z.val))
    (h23 : s 23 = liveMask a S) :
    ∃ out c, Exec eraseMarks s out c ∧
      c ≤ DropKeyMachine.budget n a.edges.length+ColumnTableMachine.budget n a.edges.length+
        zs.length*markCost n a.edges.length a.width+25 ∧
      out 23 = liveMask a (strip a (S.filter fun j => a.code true j ≠ y) (zs.filterMap (a.markAt R y)).toFinset) := by
  obtain ⟨d,c,hd,hc,hd23⟩ := drop_column a S y s hin.cols hin.key h23
  obtain ⟨g,v,hg,hv,h15⟩ := load_exec a R y (fun j => Data.unary (a.code false j)) 18 d
    ((hd.frame 19 (by decide)).trans hin.cols) ((hd.frame 20 (by decide)).trans hin.mask)
    ((hd.frame 22 (by decide)).trans hin.key) ((hd.frame 18 (by decide)).trans hin.rows)
  obtain ⟨out,l,ho,hl,ho23⟩ := mark_loop a R y zs _ g
    ((hg.frame 14 (by decide)).trans ((hd.frame 14 (by decide)).trans h14)) h15
    ((hg.frame 18 (by decide)).trans ((hd.frame 18 (by decide)).trans hin.rows)) ((hg.frame 23 (by decide)).trans hd23)
  exact ⟨out,_,Exec.seq hd (Exec.seq hg ho),by omega,ho23⟩

theorem code_exec (a : Incidences.Array G) (R F : Finset ℕ) (hr : R ⊆ a.allSlots) (quota y : ℕ)
    {l : ℕ} (w : ℕ → Array.SeedTape a.width l) (h : Hidden G) (s : Store 26) (hin : Inputs a R y s)
    (h14 : s 14 = Data.list (((w y).1::List.ofFn (w y).2).map fun j => Data.unary j.val))
    (h23 : s 23 = liveMask a (a.afterSeeds R F w)) (tape : ℕ → Fin 2) (i q : ℕ) :
    let slots := a.columnSlot R hr false quota y
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13
      code s i q out i (q+if (slots (w y).1).isSome then 1 else 0) c ∧ c ≤ budget n a.edges.length a.width l ∧
      out 23 = liveMask a (a.afterSeeds R (if Mask.bad h slots (w y).1 then insert y F else F) w) := by
  let slots := a.columnSlot R hr false quota y
  obtain ⟨d,c,hd,hc,h16,h14'⟩ := anchor_exec a R hr quota y _ _ h s hin h14 tape i q
  have hd23 := (hd.frame 23 (by decide)).trans h23
  cases hz : Mask.bad h slots (w y).1 with
  | false =>
    refine ⟨d,_,BlockExec.seq hd (BlockExec.branch_nil (by simpa [slots] using h16.trans (congrArg Data.bit hz))
      (.base (.pure (Exec.skip d) i))),by unfold budget; omega,?_⟩
    simpa [← show slots = a.columnSlot R hr false quota y from rfl,hz] using hd23
  | true =>
    have hin' : Inputs a R y d := ⟨(hd.frame 18 (by decide)).trans hin.rows,
      (hd.frame 19 (by decide)).trans hin.cols,(hd.frame 20 (by decide)).trans hin.mask,
      (hd.frame 21 (by decide)).trans hin.arcs,(hd.frame 22 (by decide)).trans hin.key⟩
    obtain ⟨out,v,ho,hv,ho23⟩ := erase_exec a R _ y (List.ofFn (w y).2) d hin' h14' hd23
    refine ⟨out,_,BlockExec.seq hd (BlockExec.branch_pair (h16.trans (congrArg Data.bit hz)) (.base (.pure ho i))),?_,?_⟩
    · simp only [List.length_ofFn] at hv; unfold budget; omega
    · rw [← show slots = a.columnSlot R hr false quota y from rfl,hz,if_pos rfl]
      apply ho23.trans; congr 1; ext j
      simp [strip,Array.afterSeeds,Array.marks,Finset.biUnion_insert]
      tauto

end OptimalSorting.SeedColumnMachine
