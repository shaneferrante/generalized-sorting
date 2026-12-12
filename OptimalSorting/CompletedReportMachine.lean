import OptimalSorting.RemainderMachine

namespace OptimalSorting.CompletedReportMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine SearchProgram.Layout TraversalStepMachine
variable {n : ℕ} {G : Graph n}

def remaining (a : Incidences.Array G) (R I S : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota : ℕ) (h : Hidden G) :=
  a.remainder R rev quota ⟨S,(ReplayReportMachine.result a R I S hr rev quota h).1⟩
def setup : List (Op 48) := [.copy 24 40,.copy 25 41,.copy 26 42,.copy 29 47]
def applyQuota : Code 48 := .seq (opsCode setup) (RemainderMachine.code.rename (ReplayReportMachine.low (by decide)))
def code : Block 48 := .seq ReplayReportMachine.code (.base (.pure applyQuota))
def budget (n m count quota : ℕ) := ReplayReportMachine.callBudget n m count quota+RemainderMachine.budget n m count+11

set_option maxRecDepth 30000 in
private theorem keep : ∀ j : Fin 48, 40≤j.val → j∉ReplayReportMachine.code.writes := by decide

set_option maxRecDepth 30000 in
theorem code_exec (a : Incidences.Array G) (R I S : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (hS : S ⊆ I.image (a.code (!rev))) (quota : ℕ) (h : Hidden G) (s : Store 48)
    (hin : ReplayReportMachine.Inputs a R I S hr rev quota h s) (tape : ℕ → Fin 2) (i q : ℕ) :
    let z := ReplayReportMachine.result a R I S hr rev quota h
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 code s i q out i (q+z.2) c ∧
      c≤budget n a.edges.length I.card quota ∧ out 38 = liveMask a (remaining a R I S hr rev quota h) := by
  let p := a.layout R hr rev quota
  let known := CrossTableMachine.learned p I h
  let z := ReplayReportMachine.result a R I S hr rev quota h
  let report : Report := ⟨S,z.1⟩
  obtain ⟨d,c,hd,hc,d39⟩ := ReplayReportMachine.code_exec a R I S hr hI rev hS quota h s hin tape i q
  have ds := hin.transport (fun j hj => hd.frame j (keep j hj))
  let g := opsRun setup d
  have hg : Exec (opsCode setup) d g 9 := opsCode_exec ..
  have hh : RemainderMachine.Inputs a R rev quota report (g ∘ ReplayReportMachine.low (by decide)) := by
    constructor <;> first | exact d39 | simp [g,setup,opsRun,Op.apply,Function.comp_apply,ReplayReportMachine.low,
      ds.rows,ds.cols,ds.mask,ds.quotaVal]
  have hcard : S.card≤I.card := (card_le_card hS).trans card_image_le
  have count := (CanonicalReplay.bounded p h known I S S.card ∅ ∅).1.trans hcard
  have bound (y : ℕ) (hy : y∈S) : y≤B n a.edges.length := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (hS hy); exact SplitMachine.identifier_bound _ _ (mem_range.mp (hI hj))
  obtain ⟨u,l,hu,hl,u38⟩ := RemainderMachine.code_exec a R hr rev quota report
    (RemainderCellMachine.report_bounds a R I S hr rev quota h) bound I.card hcard count _ hh
  obtain ⟨out,ho,r⟩ := hu.rename _ (ReplayReportMachine.low_inj _) g rfl
  exact ⟨out,_,BlockExec.seq hd (.base (.pure (Exec.seq hg ho) i)),by unfold budget; omega,(congrFun r 38).trans u38⟩

end OptimalSorting.CompletedReportMachine
