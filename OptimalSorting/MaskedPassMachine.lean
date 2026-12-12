import OptimalSorting.SearchPassMachine
import OptimalSorting.WitnessFilterRAM

namespace OptimalSorting.MaskedPassMachine
open Model Incidences Finset SampleCount GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine SearchProgram.Layout WitnessFilterMachine
variable {n : ℕ} {G : Graph n}

abbrev Draw (n D N : ℕ) := Tape N (Fin (WitnessMachine.domain n D))
structure Inputs (a : Incidences.Array G) (A R : Finset ℕ) (rev : Bool) (quota t K : ℕ) {k N : ℕ}
    (w : Tape (a.columns A rev).card (Tape k (Fin a.width))) (draw : Draw n a.width N) (s : Store 54) : Prop where
  width : s 41 = Data.unary a.width
  threshold : s 42 = Data.unary t
  packet : s 43 = .pair (PairDrawMachine.columnPayload a A rev w) (WitnessMachine.indices draw)
  rows : s 48 = SplitMachine.table a rev
  cols : s 49 = SplitMachine.table a (!rev)
  mask : s 50 = liveMask a R
  arcs : s 51 = SplitMachine.arcs a
  quotaVal : s 52 = Data.unary quota
  cap : s 53 = Data.unary K

def visits (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota : ℕ)
    (hd : 0<a.width) {k N : ℕ} (w : Tape (a.columns A rev).card (Tape k (Fin a.width))) (draw : Draw n a.width N) (h : Hidden G) :=
  ((samples draw).map (charge (a.layout R hr rev quota) h R (a.columnSlot R hr rev quota) (maskFamily a A rev hd w))).sum

def reported (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota t K : ℕ)
    (hd : 0<a.width) {k N : ℕ} (w : Tape (a.columns A rev).card (Tape k (Fin a.width))) (draw : Draw n a.width N) (h : Hidden G) :
    Model.Run (Option Report) :=
  let I := selected a A R hr rev quota t hd w draw h
  let z := SearchPassMachine.search a R I hr rev quota K h
  ⟨z.value,visits a A R hr rev quota hd w draw h+z.queries,0⟩

def outcome (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota t K : ℕ)
    (hd : 0<a.width) {k N : ℕ} (w : Tape (a.columns A rev).card (Tape k (Fin a.width))) (draw : Draw n a.width N) (h : Hidden G) :
    Model.Run (Option (Finset ℕ)) :=
  let z := reported a A R hr rev quota t K hd w draw h
  ⟨z.value.map (a.remainder R rev quota),z.queries,0⟩

theorem subset (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota t K : ℕ)
    (hd : 0<a.width) {k N : ℕ} (w : Tape (a.columns A rev).card (Tape k (Fin a.width))) (draw : Draw n a.width N) (h : Hidden G)
    (U : Finset ℕ) (hU : (outcome a A R hr rev quota t K hd w draw h).value = some U) : U⊆R := by
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp hU
  exact a.remainder_subset R rev quota r

theorem reported_run (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota t K : ℕ)
    (hd : 0<a.width) {k N : ℕ} (w : Tape (a.columns A rev).card (Tape k (Fin a.width))) (draw : Draw n a.width N) (h : Hidden G)
    (bits : ℕ → Bool) (i : ℕ) :
    Model.run h bits (a.masked R (PairParameters.padding n a.width) hr rev quota t K (maskFamily a A rev hd w)
      (fun x => WitnessMachine.item n a.width (draw x))) i = reported a A R hr rev quota t K hd w draw h := by
  have he := WitnessFilterMachine.maskDraws_run (a.layout R hr rev quota) h bits i R (a.columnSlot R hr rev quota) t (maskFamily a A rev hd w)
    (fun J => (a.layout R hr rev quota).search J K) (samples draw) ∅
  have hs : sampleList (fun x => WitnessMachine.item n a.width (draw x)) = samples draw := by simp [samples,sampleList,WitnessMachine.item_val]
  rw [Array.masked,hs,he,SearchPassMachine.search_run]
  rfl

def setup : List (Op 54) := [.copy 25 43,.copy 26 42,.copy 27 41,.copy 28 49,.copy 30 50,.copy 31 51]
def witness : Block 54 := .seq (.base (.pure (opsCode setup))) (.seq (WitnessFilterMachine.pass.rename (SearchPassMachine.low (by decide)))
  (.base (.pure (.op (.copy 44 33)))))
def code : Block 54 := .seq witness SearchPassMachine.code
def budget (n m D t k N quota : ℕ) := passBudget n m D t k N+SearchPassMachine.budget n m N quota+17

theorem search_mono (n m quota j k : ℕ) (hj : j≤k) : SearchPassMachine.budget n m j quota ≤ SearchPassMachine.budget n m k quota := by
  have hr := ReplayReportMachine.budget_mono_count n m quota j k hj
  unfold SearchPassMachine.budget OrderedCrossMachine.budget SearchOrderMachine.budget SearchOrderMachine.enumCost SearchOrderMachine.buildCost
    PrecedenceMatrixMachine.columnCost CrossTableMachine.budget CrossTableMachine.prepBudget WitnessIndexMask.budget CrossTableMachine.oneCost
    RowScanMachine.budget RawTraversalMachine.budget CompletedReportMachine.budget RemainderMachine.budget RemainderCellMachine.budget
    RemainderCellMachine.quotaCost QuotaGroupsMachine.budget
  dsimp only; gcongr

set_option maxRecDepth 30000 in
theorem code_exec (a : Incidences.Array G) (A R : Finset ℕ) (ha : A⊆a.allSlots) (hR : R⊆A) (rev : Bool) (quota t K : ℕ)
    (hd : 0<a.width) {k N : ℕ} (w : Tape (a.columns A rev).card (Tape k (Fin a.width))) (draw : Draw n a.width N)
    (h : Hidden G) (s : Store 54) (hs : Inputs a A R rev quota t K w draw s) (tape : ℕ → Fin 2) (i q : ℕ) :
    let z := outcome a A R (hR.trans ha) rev quota t K hd w draw h
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 code s i q out i (q+z.queries) c ∧
      c≤budget n a.edges.length a.width t k N quota ∧ out 47 = SearchPassMachine.encode a z.value := by
  let hr := hR.trans ha
  let I := selected a A R hr rev quota t hd w draw h
  have hI : I⊆a.allSlots := by
    apply Finset.Subset.trans (s₂ := R) _ hr
    intro j hj; by_contra hn
    simp [I,selected,accumulate_eq,accepted,Mask.bad,SearchProgram.Layout.slot,hn] at hj
  have hcard : I.card≤N := by
    unfold I selected; rw [accumulate_eq,empty_union]
    exact (card_le_card (filter_subset ..)).trans ((List.toFinset_card_le _).trans_eq (by simp [samples]))
  let d := opsRun setup s
  have hd' : Exec (opsCode setup) s d 13 := opsCode_exec ..
  have hh : PassInputs a A R rev t w draw (d ∘ SearchPassMachine.low (by decide)) := by
    constructor <;> simp [d,setup,opsRun,Op.apply,Function.comp_apply,SearchPassMachine.low,hs.packet,hs.threshold,hs.width,hs.cols,hs.mask,hs.arcs]
  obtain ⟨v,c,hv,hc,v33⟩ := pass_exec a A R ha hR rev quota t hd w draw _ hh h tape i q
  obtain ⟨g,hg,r⟩ := hv.rename _ (SearchPassMachine.low_inj _) d rfl
  let b := (Op.copy (44 : Fin 54) 33).apply g
  have hb : Exec (.op (.copy 44 33)) g b 1 := Exec.op _ _
  have he : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 witness s i q b i
      (q+visits a A R hr rev quota hd w draw h) _ := BlockExec.seq (.base (.pure hd' i)) (BlockExec.seq hg (.base (.pure hb i)))
  have hs' : SearchPassMachine.Inputs a R I rev quota K b := ⟨by simpa [b,Op.apply,I,ReplayStepMachine.rowData] using (congrFun r 33).trans v33,
    (he.frame 48 (by decide)).trans hs.rows,(he.frame 49 (by decide)).trans hs.cols,(he.frame 50 (by decide)).trans hs.mask,
    (he.frame 51 (by decide)).trans hs.arcs,(he.frame 52 (by decide)).trans hs.quotaVal,(he.frame 53 (by decide)).trans hs.cap⟩
  obtain ⟨out,l,ho,hl,h47⟩ := SearchPassMachine.code_exec a R I hr hI rev quota K h b hs' tape i _
  have hm := search_mono n a.edges.length quota _ _ hcard
  exact ⟨out,_,by simpa only [outcome,reported,Nat.add_assoc,I] using BlockExec.seq he ho,by unfold budget; omega,h47⟩

end OptimalSorting.MaskedPassMachine
