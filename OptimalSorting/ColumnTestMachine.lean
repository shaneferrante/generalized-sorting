import OptimalSorting.ThresholdMachine
import OptimalSorting.OrdinaryScreen
import GeneralizedSorting.MachineListLength

namespace OptimalSorting.ColumnTestMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine SampleCount TallyMachine
variable {n : ℕ} {G : Graph n}

/-- Keep the padded column in register 15 and compute the sample length directly
from the offset list in register 14. -/
def prepare : Code 26 := .seq (opsCode [.copy 15 13,.copy 0 14])
  (.seq (lengthCode.rename (low (by decide))) (.op (.copy 20 1)))

theorem prepare_exec (cells offsets : List Data) (s : Store 26)
    (h13 : s 13 = Data.list cells) (h14 : s 14 = Data.list offsets) :
    ∃ t, Exec prepare s t (4*offsets.length+13) ∧ t 15 = Data.list cells ∧ t 20 = Data.unary offsets.length := by
  let ops : List (Op 26) := [.copy 15 13,.copy 0 14]
  let a := opsRun ops s
  have ha : Exec (opsCode ops) s a 5 := opsCode_exec ..
  obtain ⟨u,hu,h1,_⟩ := lengthCode_exec offsets (a ∘ low (by decide))
    (by simp [a,ops,opsRun,Op.apply,low,Function.comp_apply,h14])
  obtain ⟨b,hb,hr⟩ := hu.rename _ (low_inj _) a rfl
  let t := (Op.copy (20 : Fin 26) 1).apply b
  have ht : Exec (.op (.copy 20 1)) b t 1 := Exec.op _ _
  refine ⟨t,?_,(ht.frame 15 (by decide)).trans ((hb.frame 15 (by decide)).trans ?_),
    (show t 20 = b 1 by simp [t,Op.apply]).trans ((congrFun hr 1).trans h1)⟩
  · have hh := Exec.seq ha (Exec.seq hb ht); convert hh using 1; omega
  · simp [a,ops,opsRun,Op.apply,h13]

def code (A B : ℕ) : Block 26 :=
  .seq (.base (.pure (ColumnTableMachine.code.rename (low (by decide)))))
    (.seq (.base (.pure prepare)) (.seq tallyBlock (.base (.pure (ThresholdMachine.test A B)))))

structure Inputs (a : Incidences.Array G) (R : Finset ℕ) (rev : Bool) (y t : ℕ) (zs : List (Fin a.width))
    (s : Store 26) : Prop where
  col : s 6 = SplitMachine.table a (!rev)
  mask : s 8 = liveMask a R
  arcs : s 9 = SplitMachine.arcs a
  key : s 10 = Data.unary y
  offsets : s 14 = Data.list (zs.map fun z => Data.unary z.val)
  threshold : s 18 = Data.unary t
  width : s 19 = Data.unary a.width

def budget (n m D t k A B : ℕ) := ColumnTableMachine.budget n m + 4*k+22 +
  rawBudget n D k + ThresholdMachine.testCost t D k k A B

theorem code_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (quota y t A B : ℕ) (zs : List (Fin a.width)) (h : Hidden G) (s : Store 26)
    (hin : Inputs a R rev y t zs s) (tape : ℕ → Fin 2) (i q : ℕ) :
    let slots := a.columnSlot R hr rev quota y
    ∃ out c, BlockExec (Repair.graph G) (fun z => z.answer (Repair.hidden h)) tape 0 1 13
      (code A B) s i q out i (q+zs.countP (fun z => (slots z).isSome)) c ∧
      c ≤ budget n a.edges.length a.width t zs.length A B ∧
      out 2 = Data.bit (decide (A*t*zs.length ≤ B*a.width*zs.countP (Mask.bad h slots))) := by
  let slots := a.columnSlot R hr rev quota y
  let cells := ColumnTableMachine.columnValues a R rev y (atSlot a)
  obtain ⟨u,c,hu,hc,h13⟩ := ColumnTableMachine.column_exec a R rev y (atSlot a)
    (s ∘ low (by decide)) hin.col hin.mask (hin.arcs.trans (payload a).symm) hin.key
  obtain ⟨f,hf,hfr⟩ := hu.rename _ (low_inj _) s rfl
  obtain ⟨g,hg,h15,h20⟩ := prepare_exec cells (zs.map fun z => Data.unary z.val) f
    ((congrFun hfr 13).trans h13) ((hf.frame 14 (by decide)).trans hin.offsets)
  obtain ⟨b,l,hb,hl,h16⟩ := tally_exec slots cells (ColumnTableMachine.physical_offset a R hr rev quota y) h zs g
    ((hg.frame 14 (by decide)).trans ((hf.frame 14 (by decide)).trans hin.offsets)) h15 tape i q
  have he := BlockExec.seq (.base (.pure hf i)) (BlockExec.seq (.base (.pure hg i)) hb)
  obtain ⟨out,d,hd,hle,h2⟩ := ThresholdMachine.test_exec A B t a.width zs.length (zs.countP (Mask.bad h slots)) b
    ((he.frame 18 (by decide)).trans hin.threshold) ((he.frame 19 (by decide)).trans hin.width)
    ((hb.frame 20 (by decide)).trans (by simpa using h20)) h16
  refine ⟨out,_,BlockExec.seq (.base (.pure hf i)) (BlockExec.seq (.base (.pure hg i))
    (BlockExec.seq hb (.base (.pure hd i)))),?_,h2⟩
  have hbad : zs.countP (Mask.bad h slots) ≤ zs.length := List.countP_le_length
  have hmono : ThresholdMachine.testCost t a.width zs.length (zs.countP (Mask.bad h slots)) A B ≤
      ThresholdMachine.testCost t a.width zs.length zs.length A B := by
    unfold ThresholdMachine.testCost ThresholdMachine.scaledCost
    gcongr
  simp only [List.length_map]
  unfold budget; omega

end OptimalSorting.ColumnTestMachine
