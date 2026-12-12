import OptimalSorting.ReplayReportRAM
import OptimalSorting.RawPrefixRAM

namespace OptimalSorting.ReportPrefixMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine PairDrawMachine PairSampling SamplerPairMachine SearchProgram.Layout FirstWitnessMachine
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤53) : Fin r → Fin 53 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤53) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 53 => j.val) e)

theorem frame {r : ℕ} (hr : r≤53) (b : Block r) (j : Fin 53) (hj : r≤j.val) : j ∉ (b.rename (low hr)).writes := by
  rw [Block.rename_writes]; rintro hmem
  obtain ⟨i,_,rfl⟩ := mem_image.mp hmem
  exact (Nat.not_le_of_gt i.isLt) hj

def setup : List (Op 53) := [.copy 51 0,.copy 52 1,.right 3 0,.left 4 3,.right 45 4,.right 4 3,.left 44 4,
  .right 4 4,.left 42 4,.copy 40 39,.copy 41 38,.copy 43 47,.copy 47 49,.left 4 0,.left 46 4]
def replay : Block 53 := .seq (ReplayReportMachine.code.rename (low (by decide))) (.base (.pure (opsCode [.clear 3,.pair 39 39 3])))
def finish : List (Op 53) := [.pair 0 39 51,.copy 1 52,.clear 2,.pair 2 2 2]
def choose : Block 53 := .branch 4 (.base (.pure (.op (.clear 39)))) replay
def recordBlock : Block 53 := .seq (.base (.pure (opsCode setup))) (.seq choose (.base (.pure (opsCode finish))))
def code (seed : Bool) : Block 53 := .seq ((RawPrefixMachine.code seed).rename (low (by decide)))
  (.branch 2 (.base (.pure .skip)) recordBlock)
def budget (seed : Bool) (n m D k l N t threshold cap : ℕ) :=
  RawPrefixMachine.budget seed n m D k l N t threshold cap+ReplayReportMachine.callBudget n m N (2*t)+51

def report (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (quota : ℕ) (h : Hidden G) (selected : Option (Finset ℕ)) :
    Option SearchProgram.Layout.Report × ℕ :=
  match selected with
  | none => (none,0)
  | some S =>
    let z := ReplayReportMachine.result a R I S hr false quota h
    (some ⟨S,z.1⟩,z.2)

def encode (o : Option SearchProgram.Layout.Report) :=
  o.elim Data.nil fun r => Data.pair (ReplayReportMachine.reportData r.selected r.labels) .nil

theorem raw_subset (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (quota K : ℕ) (h : Hidden G)
    (S : Finset ℕ) (hS : (RawPrefixMachine.raw a R I hr quota K h).1 = some S) : S ⊆ I.image (a.code true) := by
  let p := a.layout R hr false quota
  let C := I.image p.col
  let g := p.view (CrossTableMachine.learned p I h)
  let ys := g.topo I C C.card
  have hs : S⊆ys.toFinset := by simpa using RawTraversalMachine.trace_subset p h K ys ∅ ∅ S hS
  exact hs.trans (topo_subset g I C C.card)

def result (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (quota K : ℕ) (h : Hidden G) :=
  report a R I hr quota h (RawPrefixMachine.raw a R I hr quota K h).1

def packet (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (quota t K : ℕ) {k l N : ℕ} (w : Draws a A k l N) (h : Hidden G) :=
  Data.pair (encode (result a R (witnesses a A R hr hd quota t w h) hr quota K h).1)
    (RawPrefixMachine.packet a A R hr hd hp quota t K w h)

set_option maxRecDepth 30000 in
theorem record_exec (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N quota t K cap : ℕ) (w : Draws a A k l N) (h : Hidden G)
    (tape : ℕ → Fin 2) (i q : ℕ) (s : Store 53) (hrow : s 39 = SplitMachine.table a false)
    (hcol : s 38 = SplitMachine.table a true) (harc : s 47 = SplitMachine.arcs a) (hquota : s 49 = Data.unary quota)
    (h0 : s 0 = RawPrefixMachine.packet a A R hr hd hp quota t K w h) (h1 : s 1 = Data.unary cap) :
    let I := witnesses a A R hr hd quota t w h
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 recordBlock s i q out i
      (q+(result a R I hr quota K h).2) c ∧ c ≤ ReplayReportMachine.callBudget n a.edges.length N quota+49 ∧
      out 0 = packet a A R hr hd hp quota t K w h ∧ out 1 = Data.unary cap ∧ out 2 = Data.bit true := by
  let I := witnesses a A R hr hd quota t w h
  let d := opsRun setup s
  have hs : Exec (opsCode setup) s d 31 := opsCode_exec ..
  have d4 : d 4 = RawTraversalMachine.encodeSet (RawPrefixMachine.raw a R I hr quota K h).1 := by
    simp [d,setup,opsRun,Op.apply,h0,RawPrefixMachine.packet,I,Data.left]
  have d46 : d 46 = (d 4).left := by simp [d,setup,opsRun,Op.apply]
  have hI : I⊆a.allSlots := (CrossPrefixMachine.selected_subset ..).trans hr
  have hN : I.card≤N := CrossPrefixMachine.selected_card ..
  obtain ⟨g,c,hg,hc,g39⟩ : ∃ g c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 choose d i q g i
      (q+(result a R I hr quota K h).2) c ∧ c≤ReplayReportMachine.callBudget n a.edges.length N quota+7 ∧
      g 39 = encode (result a R I hr quota K h).1 := by
    cases hz : (RawPrefixMachine.raw a R I hr quota K h).1 with
    | none =>
      have dn : d 4 = .nil := by simpa [hz,RawTraversalMachine.encodeSet,Option.elim] using d4
      simp only [result,hz,report,Nat.add_zero]
      exact ⟨_,_,BlockExec.branch_nil dn (.base (.pure (Exec.op (.clear 39) d) i)),by omega,rfl⟩
    | some S =>
      have d4' : d 4 = .pair (ReplayStepMachine.rowData S) .nil := by
        simpa [hz,RawTraversalMachine.encodeSet,ReplayStepMachine.rowData,Option.elim] using d4
      have hh : ReplayReportMachine.Inputs a R I S hr false quota h (d ∘ low (by decide)) := by
        constructor
        all_goals first | exact d46.trans (by rw [d4']; rfl) | simp [d,setup,opsRun,Op.apply,Function.comp_apply,low,hrow,hcol,harc,
          hquota,h0,RawPrefixMachine.packet,CrossPrefixMachine.packet,OrderedCrossMachine.result,FirstWitnessMachine.packet,
          FirstWitnessMachine.output,ReplayStepMachine.rowData,I,Data.left,Data.right]
      obtain ⟨u,k,hu,hk,u39⟩ := ReplayReportMachine.code_exec a R I S hr hI false (raw_subset a R I hr quota K h S hz) quota h _ hh tape i q
      obtain ⟨f,hf,r⟩ := hu.rename _ (low_inj _) d rfl
      let g := opsRun [.clear 3,.pair 39 39 3] f
      have he : Exec (opsCode [.clear 3,.pair 39 39 3]) f g 5 := opsCode_exec ..
      have hm := ReplayReportMachine.budget_mono_count n a.edges.length quota _ _ hN
      simp only [result,hz,report]
      exact ⟨g,_,BlockExec.branch_pair d4' (BlockExec.seq hf (.base (.pure he i))),by omega,
        by simpa [g,opsRun,Op.apply,encode,Option.elim,ReplayReportMachine.result] using (congrFun r 39).trans u39⟩
  have g51 := (hg.frame 51 (by decide)).trans (show d 51 = RawPrefixMachine.packet a A R hr hd hp quota t K w h by simp [d,setup,opsRun,Op.apply,h0])
  have g52 := (hg.frame 52 (by decide)).trans (show d 52 = Data.unary cap by simp [d,setup,opsRun,Op.apply,h1])
  let out := opsRun finish g
  have ho : Exec (opsCode finish) g out 9 := opsCode_exec ..
  exact ⟨out,_,BlockExec.seq (.base (.pure hs i)) (BlockExec.seq hg (.base (.pure ho i))),by omega,
    by simp [out,finish,opsRun,Op.apply,g39,g51,packet,I],by simp [out,finish,opsRun,Op.apply,g52],rfl⟩

def total (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width) (quota threshold K : ℕ)
    {k l N : ℕ} (scr : Draws a A k l N → Model.Run (Finset ℕ)) (sub : ∀ w, (scr w).value⊆A)
    (h : Hidden G) (w : Draws a A k l N) :=
  let R := (scr w).value
  let hr := (sub w).trans ha
  let I := witnesses a A R hr hd quota threshold w h
  RawPrefixMachine.total a A ha hd quota threshold K scr sub h w+(result a R I hr quota K h).2

set_option maxRecDepth 200000 in
private theorem reads_tables (seed : Bool) : ∀ j : Fin 51, 38≤j.val → j.val≠48 → j∉(RawPrefixMachine.code seed).writes := by
  cases seed <;> decide

theorem block_exec (seed : Bool) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N t threshold K cap i q : ℕ)
    (hthreshold : seed = false → threshold=t) (h : Hidden G) (tape : ℕ → Fin 2) (s : Store 53) (args : Store 49)
    (hin : Args a A k (length seed l) N args) (hctx : Context args (s ∘ low (by decide))) (hcap : s 1 = Data.unary cap)
    (ht : args 46 = Data.unary threshold) (harcs : args 47 = SplitMachine.arcs a) (hquota : s 49 = Data.unary (2*t)) (hK : s 50 = Data.unary K) :
    let v := path a A hd hp k l N seed tape cap i
    let scr := screen a A ha hd t k l N h seed
    let sub := screen_sub a A ha hd t k l N h seed
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 (code seed)
      s i q out v.next (q+(v.value.map (total a A ha hd (2*t) threshold K scr sub h)).getD 0) c ∧
      c ≤ budget seed n a.edges.length a.width k l N t threshold cap ∧ out 1 = Data.unary v.cap ∧ out 2 = Data.bit v.value.isSome ∧
      ∀ w, v.value = some w → out 0 = packet a A (scr w).value ((sub w).trans ha) hd hp (2*t) threshold K w h := by
  let v := path a A hd hp k l N seed tape cap i
  let scr := screen a A ha hd t k l N h seed
  obtain ⟨u,c,hu,hc,u1,u2,u0⟩ := RawPrefixMachine.block_exec seed a A ha hd hp k l N t threshold K cap i q hthreshold h tape
    (s ∘ low (by decide)) args hin hctx hcap ht harcs hquota hK
  obtain ⟨f,hf,r⟩ := hu.rename _ (low_inj _) s rfl
  have h1 : f 1 = Data.unary v.cap := (congrFun r 1).trans u1
  have h2 : f 2 = Data.bit v.value.isSome := (congrFun r 2).trans u2
  have keep (j : Fin 51) (hj : 38≤j.val) (hj' : j.val≠48) : f (low (by decide) j) = s (low (by decide) j) :=
    (congrFun r j).trans (hu.frame j (reads_tables seed j hj hj'))
  dsimp only
  cases hv : v.value with
  | none =>
    simp only [← show v = path a A hd hp k l N seed tape cap i from rfl,hv,Option.map_none,Option.getD_none,Nat.add_zero] at hf ⊢
    have hnil : f 2 = .nil := by simpa [hv,Data.bit] using h2
    exact ⟨f,_,BlockExec.seq hf (BlockExec.branch_nil hnil (.base (.pure (Exec.skip f) _))),by unfold budget; omega,h1,hnil,by simp⟩
  | some w =>
    let R := (scr w).value
    let hr := (screen_sub a A ha hd t k l N h seed w).trans ha
    have hok : f 2 = Data.bit true := by simpa [hv] using h2
    obtain ⟨out,vCost,ho,hl,h0,h1',h2'⟩ := record_exec a A R hr hd hp k (length seed l) N (2*t) threshold K v.cap w h tape v.next _ f
      ((keep 39 (by decide) (by decide)).trans ((hctx 39 (by decide) (by decide)).trans hin.row)) ((keep 38 (by decide) (by decide)).trans ((hctx 38 (by decide) (by decide)).trans hin.col))
      ((keep 47 (by decide) (by decide)).trans ((hctx 47 (by decide) (by decide)).trans harcs)) ((keep 49 (by decide) (by decide)).trans hquota)
      ((congrFun r 0).trans (u0 w hv)) h1
    simp only [← show v = path a A hd hp k l N seed tape cap i from rfl,hv,Option.map_some,Option.getD_some] at hf ⊢
    refine ⟨out,1+c+(1+vCost),?_,by unfold budget; omega,h1',h2',?_⟩
    · simpa only [total,Nat.add_assoc] using BlockExec.seq hf (BlockExec.branch_pair (a := .base (.pure .skip)) hok ho)
    · rintro _ ⟨⟩; exact h0

end OptimalSorting.ReportPrefixMachine
