import OptimalSorting.CompletedReportMachine
import OptimalSorting.RawTraversalRAM

namespace OptimalSorting.SearchPassMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine SearchProgram.Layout TraversalStepMachine
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤54) : Fin r → Fin 54 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤54) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 54 => j.val) e)

structure Inputs (a : Incidences.Array G) (R I : Finset ℕ) (rev : Bool) (quota K : ℕ) (s : Store 54) : Prop where
  witnesses : s 44 = ReplayStepMachine.rowData I
  rows : s 48 = SplitMachine.table a rev
  cols : s 49 = SplitMachine.table a (!rev)
  mask : s 50 = liveMask a R
  arcs : s 51 = SplitMachine.arcs a
  quotaVal : s 52 = Data.unary quota
  cap : s 53 = Data.unary K

theorem Inputs.transport {a : Incidences.Array G} {R I : Finset ℕ} {rev : Bool} {quota K : ℕ} {s out : Store 54}
    (hs : Inputs a R I rev quota K s) (he : ∀ j : Fin 54, j.val=44 ∨ 48≤j.val → out j=s j) : Inputs a R I rev quota K out :=
  ⟨(he 44 (by decide)).trans hs.witnesses,(he 48 (by decide)).trans hs.rows,(he 49 (by decide)).trans hs.cols,
    (he 50 (by decide)).trans hs.mask,(he 51 (by decide)).trans hs.arcs,(he 52 (by decide)).trans hs.quotaVal,(he 53 (by decide)).trans hs.cap⟩

def raw (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota K : ℕ) (h : Hidden G) :=
  RawTraversalMachine.trace (a.layout R hr rev quota) h K (OrderedCrossMachine.order a R I hr rev quota h) (∅,∅)

def scanCost (p : SearchProgram.Layout G) (I : Finset ℕ) := p.crossCost (I.image p.row) (sortRows (I.image p.col))

def replay (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota : ℕ) (h : Hidden G) :
    Option (Finset ℕ) → Model.Run (Option Report)
  | none => ⟨none,0,0⟩
  | some S =>
    let z := ReplayReportMachine.result a R I S hr rev quota h
    ⟨some ⟨S,z.1⟩,z.2,0⟩

def search (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota K : ℕ) (h : Hidden G) :=
  let p := a.layout R hr rev quota
  let s := raw a R I hr rev quota K h
  let r := replay a R I hr rev quota h s.1
  Model.Run.mk r.value (scanCost p I+s.2+r.queries) 0

def remaining (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota K : ℕ) (h : Hidden G) :=
  (search a R I hr rev quota K h).value.map (a.remainder R rev quota)
def encode (a : Incidences.Array G) (S : Option (Finset ℕ)) := S.elim Data.nil fun U => Data.pair (liveMask a U) .nil

theorem search_run (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota K : ℕ)
    (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    Model.run h bits ((a.layout R hr rev quota).search I K) i = search a R I hr rev quota K h := by
  let p := a.layout R hr rev quota
  let known := CrossTableMachine.learned p I h
  let ys := OrderedCrossMachine.order a R I hr rev quota h
  let finish := fun S => p.replay known I S S.card ∅ ∅ (fun ls => Model.Program.done (some (Report.mk S ls)))
  let next : Model.Program G (Option Report) := p.raw K (.done none) finish ys ∅ ∅
  have cross : Model.run h bits (p.search I K) i = ⟨(Model.run h bits next i).value,(Model.run h bits next i).queries+scanCost p I,(Model.run h bits next i).bits⟩ :=
    p.cross_run h bits i (I.image p.row) _ (sortRows (I.image p.col)) (fun _ => ∅)
  let s := raw a R I hr rev quota K h
  have hraw : let r := Model.run h bits (s.1.elim (.done none) finish) i
      Model.run h bits next i = ⟨r.value,s.2+r.queries,r.bits⟩ := RawTraversalMachine.trace_run p h K ys ∅ ∅ _ _ bits i
  change Model.run h bits (p.search I K) i = _
  rw [cross,hraw]
  simp only [search,← show s = raw a R I hr rev quota K h from rfl]
  cases hz : s.1 with
  | none => simp [Option.elim,replay,Model.run,p,Nat.add_comm]
  | some S => simp [Option.elim,replay,finish,CanonicalReplay.trace_run,Model.run,ReplayReportMachine.result,p,known,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def orderSetup : List (Op 54) := [.copy 22 48,.copy 23 49,.copy 24 50,.copy 25 51,.copy 26 44]
def ordered : Block 54 := .seq (.base (.pure (opsCode orderSetup))) (OrderedCrossMachine.code.rename (low (by decide)))
def rawSetup : List (Op 54) := [.left 31 32,.right 45 32,.copy 22 48,.copy 23 49,.copy 24 50,.copy 25 51,.copy 30 52,.copy 29 53]
def traverse : Block 54 := .seq (.base (.pure (opsCode rawSetup))) (RawTraversalMachine.code.rename (low (by decide)))
def replaySetup : List (Op 54) := [.left 46 33,.copy 40 48,.copy 41 49,.copy 42 50,.copy 43 51,.copy 47 52]
def complete : Block 54 := .seq (.base (.pure (opsCode replaySetup))) (.seq (CompletedReportMachine.code.rename (low (by decide)))
  (.base (.pure (opsCode [.clear 3,.pair 47 38 3]))))
def decideCap : Block 54 := .branch 33 (.base (.pure (.op (.clear 47)))) complete
def code : Block 54 := .seq ordered (.seq traverse decideCap)
def budget (n m count quota : ℕ) := OrderedCrossMachine.budget n m count+RawTraversalMachine.budget n m quota count+
  CompletedReportMachine.budget n m count quota+55

theorem order_bounds (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots) (rev : Bool) (quota : ℕ) (h : Hidden G) :
    let ys := OrderedCrossMachine.order a R I hr rev quota h
    ys.length≤I.card ∧ ys.toFinset⊆I.image (a.code (!rev)) ∧ ∀ y∈ys,y≤B n a.edges.length := by
  let p := a.layout R hr rev quota
  let C := I.image p.col
  let g := p.view (CrossTableMachine.learned p I h)
  have sub := topo_subset g I C C.card
  refine ⟨(OrderedCrossMachine.length_topo g I C C.card).trans card_image_le,sub,?_⟩
  intro y hy; obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub (List.mem_toFinset.mpr hy))
  exact SplitMachine.identifier_bound _ _ (mem_range.mp (hI hj))

set_option maxRecDepth 30000 in
theorem ordered_exec (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (quota K : ℕ) (h : Hidden G) (s : Store 54) (hs : Inputs a R I rev quota K s) (tape : ℕ → Fin 2) (i q : ℕ) :
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 ordered s i q out i
      (q+scanCost (a.layout R hr rev quota) I) c ∧ c≤OrderedCrossMachine.budget n a.edges.length I.card+12 ∧
      out 32 = OrderedCrossMachine.result a R I hr rev quota h := by
  let d := opsRun orderSetup s
  have hd : Exec (opsCode orderSetup) s d 11 := opsCode_exec ..
  have hh : CrossTableMachine.Inputs a R I rev (d ∘ low (by decide)) := by
    constructor <;> simp [d,orderSetup,opsRun,Op.apply,Function.comp_apply,low,hs.rows,hs.cols,hs.mask,hs.arcs,hs.witnesses,ReplayStepMachine.rowData]
  obtain ⟨v,c,hv,hc,v32⟩ := OrderedCrossMachine.code_exec a R I hr hI rev quota h _ hh tape i q
  obtain ⟨out,ho,r⟩ := hv.rename _ (low_inj _) d rfl
  exact ⟨out,_,BlockExec.seq (.base (.pure hd i)) ho,by omega,(congrFun r 32).trans v32⟩

set_option maxRecDepth 30000 in
theorem traverse_exec (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (quota K : ℕ) (h : Hidden G) (s : Store 54) (hs : Inputs a R I rev quota K s) (h32 : s 32 = OrderedCrossMachine.result a R I hr rev quota h)
    (tape : ℕ → Fin 2) (i q : ℕ) :
    let z := raw a R I hr rev quota K h
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 traverse s i q out i (q+z.2) c ∧
      c≤RawTraversalMachine.budget n a.edges.length quota I.card+18 ∧ out 33 = RawTraversalMachine.encodeSet z.1 ∧
      out 45 = CrossTableMachine.crossTable a R I hr rev quota h := by
  let d := opsRun rawSetup s
  have hd : Exec (opsCode rawSetup) s d 17 := opsCode_exec ..
  let ys := OrderedCrossMachine.order a R I hr rev quota h
  obtain ⟨hlen,_,bound⟩ := order_bounds a R I hr hI rev quota h
  have hh : Tables a R rev (d ∘ low (by decide)) := by
    constructor <;> simp [d,rawSetup,opsRun,Op.apply,Function.comp_apply,low,hs.rows,hs.cols,hs.mask,hs.arcs]
  obtain ⟨v,c,hv,hc,v33⟩ := RawTraversalMachine.code_exec a R hr rev quota K ys bound h _ hh
    (by simp [d,rawSetup,opsRun,Op.apply,Function.comp_apply,low,hs.quotaVal])
    (by simp [d,rawSetup,opsRun,Op.apply,Function.comp_apply,low,hs.cap])
    (by simp [d,rawSetup,opsRun,Op.apply,Function.comp_apply,low,h32,OrderedCrossMachine.result,ys,Data.left]) tape i q
  obtain ⟨out,ho,r⟩ := hv.rename _ (low_inj _) d rfl
  have hm : RawTraversalMachine.budget n a.edges.length quota ys.length ≤ RawTraversalMachine.budget n a.edges.length quota I.card := by
    unfold RawTraversalMachine.budget; gcongr
  exact ⟨out,_,BlockExec.seq (.base (.pure hd i)) ho,by omega,(congrFun r 33).trans v33,
    (ho.frame 45 (by decide)).trans (by simp [d,rawSetup,opsRun,Op.apply,h32,OrderedCrossMachine.result,Data.right])⟩

set_option maxRecDepth 30000 in
theorem cap_exec (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (quota K : ℕ) (h : Hidden G) (s : Store 54) (hs : Inputs a R I rev quota K s)
    (h33 : s 33 = RawTraversalMachine.encodeSet (raw a R I hr rev quota K h).1) (h45 : s 45 = CrossTableMachine.crossTable a R I hr rev quota h)
    (tape : ℕ → Fin 2) (i q : ℕ) :
    let z := replay a R I hr rev quota h (raw a R I hr rev quota K h).1
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 decideCap s i q out i (q+z.queries) c ∧
      c≤CompletedReportMachine.budget n a.edges.length I.card quota+21 ∧ out 47 = encode a (remaining a R I hr rev quota K h) := by
  dsimp only [remaining,search]
  cases hz : (raw a R I hr rev quota K h).1 with
  | none =>
    have hn : s 33 = .nil := by simpa [hz,RawTraversalMachine.encodeSet,Option.elim] using h33
    exact ⟨_,_,BlockExec.branch_nil hn (.base (.pure (Exec.op (.clear 47) s) i)),by omega,by simp [encode,Option.elim,replay,Op.apply]⟩
  | some S =>
    have hop : s 33 = .pair (ReplayStepMachine.rowData S) .nil := by simpa [hz,RawTraversalMachine.encodeSet,Option.elim,ReplayStepMachine.rowData] using h33
    have hS : S⊆I.image (a.code (!rev)) := by
      have sub := RawTraversalMachine.trace_subset (a.layout R hr rev quota) h K (OrderedCrossMachine.order a R I hr rev quota h) ∅ ∅ S hz
      exact (by simpa using sub : S⊆(OrderedCrossMachine.order a R I hr rev quota h).toFinset).trans (order_bounds a R I hr hI rev quota h).2.1
    let d := opsRun replaySetup s
    have hd : Exec (opsCode replaySetup) s d 13 := opsCode_exec ..
    have hh : ReplayReportMachine.Inputs a R I S hr rev quota h (d ∘ low (by decide)) := by
      constructor <;> simp [d,replaySetup,opsRun,Op.apply,Function.comp_apply,low,hs.rows,hs.cols,hs.mask,hs.arcs,hs.witnesses,hs.quotaVal,hop,Data.left,h45]
    obtain ⟨u,c,hu,hc,u38⟩ := CompletedReportMachine.code_exec a R I S hr hI rev hS quota h _ hh tape i q
    obtain ⟨f,hf,r⟩ := hu.rename _ (low_inj _) d rfl
    let out := opsRun [.clear 3,.pair 47 38 3] f
    have ho : Exec (opsCode [.clear 3,.pair 47 38 3]) f out 5 := opsCode_exec ..
    exact ⟨out,_,BlockExec.branch_pair hop (BlockExec.seq (.base (.pure hd i)) (BlockExec.seq hf (.base (.pure ho i)))),
      by omega,by simpa [out,opsRun,Op.apply,encode,replay,Option.elim,CompletedReportMachine.remaining,hz] using (congrFun r 38).trans u38⟩

set_option maxRecDepth 30000 in
theorem code_exec (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (quota K : ℕ) (h : Hidden G) (s : Store 54) (hs : Inputs a R I rev quota K s) (tape : ℕ → Fin 2) (i q : ℕ) :
    let z := search a R I hr rev quota K h
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 code s i q out i (q+z.queries) c ∧
      c≤budget n a.edges.length I.card quota ∧ out 47 = encode a (remaining a R I hr rev quota K h) := by
  have save₁ : ∀ j : Fin 54, j.val=44 ∨ 48≤j.val → j∉ordered.writes := by decide
  have save₂ : ∀ j : Fin 54, j.val=44 ∨ 48≤j.val → j∉traverse.writes := by decide
  obtain ⟨d,c,hd,hc,d32⟩ := ordered_exec a R I hr hI rev quota K h s hs tape i q
  have ds := hs.transport (fun j hj => hd.frame j (save₁ j hj))
  obtain ⟨g,l,hg,hl,g33,g45⟩ := traverse_exec a R I hr hI rev quota K h d ds d32 tape i _
  obtain ⟨out,k,ho,hk,h47⟩ := cap_exec a R I hr hI rev quota K h g
    (ds.transport (fun j hj => hg.frame j (save₂ j hj))) g33 g45 tape i _
  exact ⟨out,_,by simpa only [search,Nat.add_assoc] using BlockExec.seq hd (BlockExec.seq hg ho),by unfold budget; omega,h47⟩

end OptimalSorting.SearchPassMachine
