import OptimalSorting.ColumnSamplerMachine
import OptimalSorting.OffsetTable
import OptimalSorting.ActiveColumnsMachine
import OptimalSorting.OrdinaryRAM

namespace OptimalSorting.SampledColumnsMachine
open Model Incidences Finset SampleCount GeneralizedSorting GeneralizedSorting.Machine RandomRAM
open PhysicalCellMachine SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (hr : r ≤ 36) : Fin r → Fin 36 := Fin.castLE hr
theorem low_inj {r : ℕ} (hr : r ≤ 36) : Function.Injective (low hr) :=
  fun _ _ h => Fin.ext (congrArg (fun j : Fin 36 => j.val) h)

structure Inputs (a : Incidences.Array G) (R : Finset ℕ) (rev : Bool) (k cap : ℕ) (s : Store 36) : Prop where
  col : s 30 = SplitMachine.table a (!rev)
  mask : s 31 = liveMask a R
  width : s 32 = Data.unary a.width
  sampleSize : s 33 = Data.unary k
  capReg : s 34 = Data.unary cap

def columns : Code 36 := .seq (opsCode [.copy 6 30,.copy 7 31])
  (.seq (ActiveColumnsMachine.code.rename (low (by decide))) (.op (.copy 35 9)))
def offsets : Code 36 := .seq (.op (.copy 0 32)) (OffsetTable.code.rename (low (by decide)))
def inputs : List (Op 36) := [.copy 7 32,.copy 14 1,.copy 15 34,.copy 26 33,.copy 27 35]
def sample : Block 36 := .seq (.pure columns) (.seq (.pure offsets)
  (.seq (.pure (opsCode inputs)) (ColumnSamplerMachine.block.rename (low (by decide)))))

def labels (a : Incidences.Array G) (R : Finset ℕ) (rev : Bool) := (sortRows (a.columns R rev)).map Data.unary

theorem columns_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (s : Store 36) (hc : s 30 = SplitMachine.table a (!rev)) (hm : s 31 = liveMask a R) :
    ∃ out c, Exec columns s out c ∧ c ≤ ActiveColumnsMachine.budget n a.edges.length+8 ∧
      out 35 = Data.list (labels a R rev) := by
  let ops : List (Op 36) := [.copy 6 30,.copy 7 31]
  let g := opsRun ops s
  have hg : Exec (opsCode ops) s g 5 := opsCode_exec ..
  obtain ⟨u,c,hu,hb,hu9⟩ := ActiveColumnsMachine.code_exec a R hr rev (g ∘ low (by decide))
    (by simp [g,ops,low,opsRun,Op.apply,Function.comp_apply,hc])
    (by simp [g,ops,low,opsRun,Op.apply,Function.comp_apply,hm])
  obtain ⟨f,hf,hr'⟩ := hu.rename _ (low_inj _) g rfl
  exact ⟨_,_,Exec.seq hg (Exec.seq hf (Exec.op (.copy 35 9) f)),by omega,
    by simpa [Op.apply,labels] using (congrFun hr' 9).trans hu9⟩

theorem offsets_exec (D : ℕ) (s : Store 36) (h32 : s 32 = Data.unary D) :
    ∃ out, Exec offsets s out (4*D+5) ∧ out 1 = Data.list (List.ofFn (fun z : Fin D => Data.unary z.val)) := by
  let a := (Op.copy (0 : Fin 36) 32).apply s
  have ha : Exec (.op (.copy 0 32)) s a 1 := Exec.op _ _
  obtain ⟨u,hu,hu1⟩ := OffsetTable.code_exec D (a ∘ low (by decide))
    (by simp [a,Op.apply,low,Function.comp_apply,h32])
  obtain ⟨out,ho,hr⟩ := hu.rename _ (low_inj _) a rfl
  exact ⟨out,by convert Exec.seq ha ho using 1; omega,(congrFun hr 1).trans hu1⟩

def budget (n m D k cap : ℕ) := ActiveColumnsMachine.budget n m+4*D+27+ColumnSamplerMachine.budget D k m cap

theorem card_bound (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool) :
    (a.columns R rev).card ≤ a.edges.length := by
  exact (Finset.card_image_le.trans (Finset.card_le_card hr)).trans_eq (Finset.card_range _)

theorem budget_mono (d k cap : ℕ) {l m : ℕ} (h : l ≤ m) :
    ColumnSamplerMachine.budget d k l cap ≤ ColumnSamplerMachine.budget d k m cap := by
  unfold ColumnSamplerMachine.budget ColumnSamplerMachine.unitCost VectorMachine.budget VectorMachine.unitCost
    UniformDrawMachine.budget; gcongr

def tapes {D k : ℕ} (C : Finset ℕ) (w : Tape C.card (Tape k (Fin D))) :=
  Data.list (ColumnSamplerMachine.rowsData (fun z : Fin D => Data.unary z.val) w)

theorem tapes_eq {d k : ℕ} (C : Finset ℕ) (w : Tape C.card (Tape k (Fin d))) (defaultTape : Tape k (Fin d)) :
    tapes C w = Data.list ((sortRows C).map fun y =>
      OrdinaryMachine.tapeData (Independent.extend C (ColumnDraw.asFamily C w) defaultTape y)) := by
  rw [ColumnDraw.sorted_family]
  simp only [tapes,ColumnSamplerMachine.rowsData,ColumnSamplerMachine.rowData,VectorMachine.items,
    OrdinaryMachine.tapeData,List.map_ofFn,Function.comp_def]

set_option maxRecDepth 10000 in
theorem sample_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool) (k cap i : ℕ)
    (tape : ℕ → Fin 2) (s : Store 36) (hin : Inputs a R rev k cap s) :
    let C := a.columns R rev
    let v := ColumnDraw.groups a.width k tape C.card cap i
    ∃ out c, BlockExec tape sample s i out v.next c ∧ c ≤ budget n a.edges.length a.width k cap ∧
      out 15 = Data.unary v.cap ∧ out 18 = Data.bit v.value.isSome ∧ out 35 = Data.list (labels a R rev) ∧
      ∀ w, v.value = some w → out 29 = tapes C w := by
  let C := a.columns R rev
  let ys := labels a R rev
  have hy : ys.length = C.card := by simp [ys,labels,sortRows,C]
  obtain ⟨b,c,hb,hc,hb35⟩ := columns_exec a R hr rev s hin.col hin.mask
  obtain ⟨f,hf,hf1⟩ := offsets_exec a.width b ((hb.frame 32 (by decide)).trans hin.width)
  let g := opsRun inputs f
  have hg : Exec (opsCode inputs) f g 11 := opsCode_exec ..
  have hf32 := (hf.frame 32 (by decide)).trans ((hb.frame 32 (by decide)).trans hin.width)
  have hf33 := (hf.frame 33 (by decide)).trans ((hb.frame 33 (by decide)).trans hin.sampleSize)
  have hf34 := (hf.frame 34 (by decide)).trans ((hb.frame 34 (by decide)).trans hin.capReg)
  have hf35 := (hf.frame 35 (by decide)).trans hb35
  obtain ⟨u,l,hu,hl,hu15,hu18,hu29⟩ := ColumnSamplerMachine.block_exec (fun j : Fin a.width => Data.unary j.val) tape
    k cap i ys (g ∘ low (by decide))
    (by simp [g,inputs,opsRun,Op.apply,Function.comp_apply,low,hf32])
    (by simp [g,inputs,opsRun,Op.apply,Function.comp_apply,low,hf1])
    (by simp [g,inputs,opsRun,Op.apply,Function.comp_apply,low,hf34])
    (by simp [g,inputs,opsRun,Op.apply,Function.comp_apply,low,hf33])
    (by simp [g,inputs,opsRun,Op.apply,Function.comp_apply,low,hf35,ys])
  obtain ⟨out,ho,hrep⟩ := hu.rename _ (low_inj _) g rfl
  have he := BlockExec.seq (.pure hb i) (BlockExec.seq (.pure hf i) (BlockExec.seq (.pure hg i) ho))
  have h15 := (congrFun hrep 15).trans hu15
  have h18 := (congrFun hrep 18).trans hu18
  have h29 := fun w h => (congrFun hrep 29).trans (hu29 w h)
  rw [hy] at h15 h18 h29 he hl
  refine ⟨out,_,he,?_,h15,h18,(ho.frame 35 (by decide)).trans ((hg.frame 35 (by decide)).trans hf35),h29⟩
  have hh := budget_mono a.width k cap (card_bound a R hr rev)
  unfold budget; dsimp only [C] at hl; omega

end OptimalSorting.SampledColumnsMachine
