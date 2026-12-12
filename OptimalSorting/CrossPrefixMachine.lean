import OptimalSorting.PairWitnessRefinement
import OptimalSorting.OrderedCrossMachine

namespace OptimalSorting.CrossPrefixMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine PairDrawMachine PairSampling SamplerPairMachine SearchProgram.Layout FirstWitnessMachine
variable {n : ℕ} {G : Graph n}

theorem selected_subset (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (hd : 0<a.width)
    (quota t : ℕ) {k l N : ℕ} (w : Draws a A k l N) (h : Hidden G) :
    witnesses a A R hr hd quota t w h ⊆ R := by
  intro j hj
  by_contra hR
  simp [FirstWitnessMachine.witnesses,WitnessFilterMachine.selected,WitnessFilterMachine.accumulate_eq,WitnessFilterMachine.accepted,
    Mask.bad,SearchProgram.Layout.slot,hR] at hj

def setup : List (Op 49) := [.copy 36 0,.copy 37 1,.left 26 0,.right 3 0,.left 24 3,
  .copy 22 39,.copy 23 38,.copy 25 47]
def finish : List (Op 49) := [.pair 0 32 36,.copy 1 37,.clear 2,.pair 2 2 2]
def recordBlock : Block 49 := .seq (.base (.pure (opsCode setup))) (.seq
  (OrderedCrossMachine.code.rename (PairDrawMachine.low (by decide))) (.base (.pure (opsCode finish))))
def code (seed : Bool) : Block 49 := .seq (append (screenBlock seed)) (.branch 2 (.base (.pure .skip)) recordBlock)
def budget (seed : Bool) (n m D k l N t threshold cap : ℕ) :=
  FirstWitnessMachine.budget seed n m D k l N t threshold cap + OrderedCrossMachine.budget n m N+30

def comparisons (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (quota : ℕ) :=
  let p := a.layout R hr false quota
  p.crossCost (I.image p.row) (sortRows (I.image p.col))

def packet (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (quota t : ℕ) {k l N : ℕ} (w : Draws a A k l N) (h : Hidden G) :=
  Data.pair (OrderedCrossMachine.result a R (witnesses a A R hr hd quota t w h) hr false quota h)
    (FirstWitnessMachine.output a A R hr hd hp quota t w h)

theorem selected_card (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (hd : 0<a.width)
    (quota t : ℕ) {k l N : ℕ} (w : Draws a A k l N) (h : Hidden G) :
    (witnesses a A R hr hd quota t w h).card ≤ N := by
  unfold FirstWitnessMachine.witnesses WitnessFilterMachine.selected
  rw [WitnessFilterMachine.accumulate_eq,empty_union]
  exact (card_le_card (filter_subset ..)).trans ((List.toFinset_card_le _).trans_eq (by simp [WitnessFilterMachine.samples]))

theorem record_exec (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N quota t cap : ℕ) (w : Draws a A k l N)
    (h : Hidden G) (tape : ℕ → Fin 2) (i q : ℕ) (s args : Store 49)
    (hin : Args a A k l N args) (ctx : Context args s) (harcs : args 47 = SplitMachine.arcs a)
    (h0 : s 0 = FirstWitnessMachine.output a A R hr hd hp quota t w h) (h1 : s 1 = Data.unary cap) :
    let I := witnesses a A R hr hd quota t w h
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 recordBlock s i q out i
      (q+comparisons a R I hr quota) c ∧ c ≤ OrderedCrossMachine.budget n a.edges.length N+28 ∧
      out 0 = packet a A R hr hd hp quota t w h ∧ out 1 = Data.unary cap ∧ out 2 = Data.bit true := by
  let d := opsRun setup s
  have he : Exec (opsCode setup) s d 17 := opsCode_exec ..
  let I := witnesses a A R hr hd quota t w h
  have hh : CrossTableMachine.Inputs a R I false (d ∘ PairDrawMachine.low (by decide)) := by
    constructor
    · simpa [d,setup,opsRun,Op.apply,PairDrawMachine.low,Function.comp_apply] using (ctx 39 (by decide) (by decide)).trans hin.row
    · simpa [d,setup,opsRun,Op.apply,PairDrawMachine.low,Function.comp_apply] using (ctx 38 (by decide) (by decide)).trans hin.col
    · simp [d,setup,opsRun,Op.apply,PairDrawMachine.low,Function.comp_apply,h0,FirstWitnessMachine.output,FirstWitnessMachine.packet,Data.left,Data.right]
    · simpa [d,setup,opsRun,Op.apply,PairDrawMachine.low,Function.comp_apply] using (ctx 47 (by decide) (by decide)).trans harcs
    · simp [d,setup,opsRun,Op.apply,PairDrawMachine.low,Function.comp_apply,h0,FirstWitnessMachine.output,Data.left,I]
  obtain ⟨u,c,hu,hc,h32⟩ := OrderedCrossMachine.code_exec a R I hr ((selected_subset ..).trans hr) false quota h _ hh tape i q
  obtain ⟨g,hg,rep⟩ := hu.rename _ (PairDrawMachine.low_inj _) d rfl
  have hg32 : g 32 = OrderedCrossMachine.result a R I hr false quota h := (congrFun rep 32).trans h32
  have hg36 := (hg.frame 36 (OrdinaryPrefixMachine.outer_frame _ _ _ (by decide))).trans
    (show d 36 = FirstWitnessMachine.output a A R hr hd hp quota t w h by simp [d,setup,opsRun,Op.apply,h0])
  have hg37 := (hg.frame 37 (OrdinaryPrefixMachine.outer_frame _ _ _ (by decide))).trans
    (show d 37 = Data.unary cap by simp [d,setup,opsRun,Op.apply,h1])
  let out := opsRun finish g
  have ho : Exec (opsCode finish) g out 9 := opsCode_exec ..
  have hI : I.card≤N := selected_card ..
  have mono : OrderedCrossMachine.budget n a.edges.length I.card ≤ OrderedCrossMachine.budget n a.edges.length N := by
    unfold OrderedCrossMachine.budget CrossTableMachine.budget CrossTableMachine.prepBudget CrossTableMachine.oneCost
      RowScanMachine.budget WitnessIndexMask.budget SearchOrderMachine.budget SearchOrderMachine.enumCost SearchOrderMachine.buildCost
      PrecedenceMatrixMachine.columnCost
    dsimp only; gcongr
  exact ⟨out,_,BlockExec.seq (.base (.pure he i)) (BlockExec.seq hg (.base (.pure ho i))),by omega,
    by simp [out,finish,opsRun,Op.apply,hg32,hg36,packet,I],by simp [out,finish,opsRun,Op.apply,hg37],rfl⟩

set_option maxRecDepth 200000 in
private theorem before_writes (seed : Bool) : ∀ j : Fin 49, 38≤j.val → j.val<48 → j ∉ (append (screenBlock seed)).writes := by
  cases seed <;> decide

def total (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width) (quota threshold : ℕ)
    {k l N : ℕ} (scr : Draws a A k l N → Model.Run (Finset ℕ)) (sub : ∀ w, (scr w).value⊆A)
    (h : Hidden G) (w : Draws a A k l N) :=
  let R := (scr w).value
  let hr := (sub w).trans ha
  let I := witnesses a A R hr hd quota threshold w h
  totalCost a A ha hd quota scr sub h w + comparisons a R I hr quota

theorem block_exec (seed : Bool) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N t threshold cap i q : ℕ)
    (hthreshold : seed = false → threshold=t) (h : Hidden G) (tape : ℕ → Fin 2) (s args : Store 49)
    (hin : Args a A k (length seed l) N args) (hctx : Context args s) (hcap : s 1 = Data.unary cap)
    (ht : args 46 = Data.unary threshold) (harcs : args 47 = SplitMachine.arcs a) :
    let v := path a A hd hp k l N seed tape cap i
    let scr := screen a A ha hd t k l N h seed
    let sub := screen_sub a A ha hd t k l N h seed
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 (code seed)
      s i q out v.next (q+(v.value.map (total a A ha hd (2*t) threshold scr sub h)).getD 0) c ∧
      c ≤ budget seed n a.edges.length a.width k l N t threshold cap ∧ out 1 = Data.unary v.cap ∧ out 2 = Data.bit v.value.isSome ∧
      ∀ w, v.value = some w → out 0 = packet a A (scr w).value ((sub w).trans ha) hd hp (2*t) threshold w h := by
  let v := path a A hd hp k l N seed tape cap i
  let scr := screen a A ha hd t k l N h seed
  obtain ⟨f,c,he,hc,h1,h2,h0⟩ := FirstWitnessMachine.block_exec seed a A ha hd hp k l N t threshold cap i q hthreshold h tape s args hin hctx hcap ht harcs
  have hf : Context args f := fun j h1 h2 => (he.frame j (before_writes seed j h1 h2)).trans (hctx j h1 h2)
  change f 2 = Data.bit v.value.isSome at h2
  dsimp only
  cases hv : v.value with
  | none =>
    have he' := he
    simp only [← show v = path a A hd hp k l N seed tape cap i from rfl,hv,Option.map_none,Option.getD_none,Nat.add_zero] at he' ⊢
    have hnil : f 2 = .nil := by simpa [hv,Data.bit] using h2
    exact ⟨f,_,BlockExec.seq he' (BlockExec.branch_nil hnil (.base (.pure (Exec.skip f) _))),by unfold budget; omega,
      h1,hnil,by simp⟩
  | some w =>
    let R := (scr w).value
    let hr := (screen_sub a A ha hd t k l N h seed w).trans ha
    have hok : f 2 = Data.bit true := by simpa [hv] using h2
    obtain ⟨out,u,ho,hu,hout,hcap,hok'⟩ := record_exec a A R hr hd hp k (length seed l) N (2*t) threshold v.cap w h tape v.next _ f args hin hf harcs (h0 w hv) h1
    simp only [← show v = path a A hd hp k l N seed tape cap i from rfl,hv,Option.map_some,Option.getD_some] at he ⊢
    refine ⟨out,1+c+(1+u),?_,by unfold budget; omega,hcap,hok',?_⟩
    · simpa only [total,Nat.add_assoc] using BlockExec.seq he (BlockExec.branch_pair hok ho)
    · rintro _ ⟨⟩; exact hout

end OptimalSorting.CrossPrefixMachine
