import OptimalSorting.RawTraversalRAM
import OptimalSorting.CrossPrefixRAM

namespace OptimalSorting.RawPrefixMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine PairDrawMachine PairSampling SamplerPairMachine SearchProgram.Layout FirstWitnessMachine
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤51) : Fin r → Fin 51 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤51) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 51 => j.val) e)

theorem frame {r : ℕ} (hr : r≤51) (b : Block r) (j : Fin 51) (hj : r≤j.val) : j ∉ (b.rename (low hr)).writes := by
  rw [Block.rename_writes]; rintro hmem
  obtain ⟨i,_,rfl⟩ := mem_image.mp hmem
  exact (Nat.not_le_of_gt i.isLt) hj

def setup : List (Op 51) := [.copy 36 0,.copy 37 1,.left 3 0,.left 31 3,.right 3 0,.right 3 3,.left 24 3,
  .copy 22 39,.copy 23 38,.copy 25 47,.copy 30 49,.copy 29 50]
def finish : List (Op 51) := [.pair 0 33 36,.copy 1 37,.clear 2,.pair 2 2 2]
def recordBlock : Block 51 := .seq (.base (.pure (opsCode setup))) (.seq (RawTraversalMachine.code.rename (low (by decide)))
  (.base (.pure (opsCode finish))))
def code (seed : Bool) : Block 51 := .seq ((CrossPrefixMachine.code seed).rename (low (by decide)))
  (.branch 2 (.base (.pure .skip)) recordBlock)
def budget (seed : Bool) (n m D k l N t threshold cap : ℕ) :=
  CrossPrefixMachine.budget seed n m D k l N t threshold cap+RawTraversalMachine.budget n m (2*t) N+38

def raw (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (quota K : ℕ) (h : Hidden G) :=
  RawTraversalMachine.trace (a.layout R hr false quota) h K (OrderedCrossMachine.order a R I hr false quota h) (∅,∅)

def packet (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (quota t K : ℕ) {k l N : ℕ} (w : Draws a A k l N) (h : Hidden G) :=
  Data.pair (RawTraversalMachine.encodeSet (raw a R (witnesses a A R hr hd quota t w h) hr quota K h).1)
    (CrossPrefixMachine.packet a A R hr hd hp quota t w h)

theorem order_bounds (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (quota : ℕ) (h : Hidden G) :
    let ys := OrderedCrossMachine.order a R I hr rev quota h
    ys.length ≤ I.card ∧ ∀ y∈ys, y≤TraversalStepMachine.B n a.edges.length := by
  let p := a.layout R hr rev quota
  let C := I.image p.col
  let g := p.view (CrossTableMachine.learned p I h)
  refine ⟨(OrderedCrossMachine.length_topo g I C C.card).trans card_image_le,?_⟩
  intro y hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (topo_subset g I C C.card (List.mem_toFinset.mpr hy))
  exact SplitMachine.identifier_bound a (!rev) (mem_range.mp (hI hj))

theorem record_exec (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N quota t K cap : ℕ) (w : Draws a A k l N) (h : Hidden G)
    (tape : ℕ → Fin 2) (i q : ℕ) (s : Store 51) (hrow : s 39 = SplitMachine.table a false)
    (hcol : s 38 = SplitMachine.table a true) (harc : s 47 = SplitMachine.arcs a) (hquota : s 49 = Data.unary quota)
    (hK : s 50 = Data.unary K) (h0 : s 0 = CrossPrefixMachine.packet a A R hr hd hp quota t w h) (h1 : s 1 = Data.unary cap) :
    let I := witnesses a A R hr hd quota t w h
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 recordBlock s i q out i
      (q+(raw a R I hr quota K h).2) c ∧ c ≤ RawTraversalMachine.budget n a.edges.length quota N+36 ∧
      out 0 = packet a A R hr hd hp quota t K w h ∧ out 1 = Data.unary cap ∧ out 2 = Data.bit true := by
  let I := witnesses a A R hr hd quota t w h
  let ys := OrderedCrossMachine.order a R I hr false quota h
  let d := opsRun setup s
  have hsetup : Exec (opsCode setup) s d 25 := opsCode_exec ..
  obtain ⟨hlen,bound⟩ := order_bounds a R I hr ((CrossPrefixMachine.selected_subset ..).trans hr) false quota h
  have hh : TraversalStepMachine.Tables a R false (d ∘ low (by decide)) := by
    constructor <;> simp [d,setup,opsRun,Op.apply,Function.comp_apply,low,hrow,hcol,harc,h0,CrossPrefixMachine.packet,
      FirstWitnessMachine.output,FirstWitnessMachine.packet,Data.left,Data.right]
  obtain ⟨u,c,hu,hc,u33⟩ := RawTraversalMachine.code_exec a R hr false quota K ys bound h _ hh
    (by simp [d,setup,opsRun,Op.apply,Function.comp_apply,low,hquota])
    (by simp [d,setup,opsRun,Op.apply,Function.comp_apply,low,hK])
    (by simp [d,setup,opsRun,Op.apply,Function.comp_apply,low,h0,CrossPrefixMachine.packet,OrderedCrossMachine.result,ys,I,Data.left]) tape i q
  obtain ⟨g,hg,r⟩ := hu.rename _ (low_inj _) d rfl
  have g33 : g 33 = RawTraversalMachine.encodeSet (raw a R I hr quota K h).1 := (congrFun r 33).trans u33
  have g36 := (hg.frame 36 (frame _ _ _ (by decide))).trans (show d 36 = CrossPrefixMachine.packet a A R hr hd hp quota t w h by simp [d,setup,opsRun,Op.apply,h0])
  have g37 := (hg.frame 37 (frame _ _ _ (by decide))).trans (show d 37 = Data.unary cap by simp [d,setup,opsRun,Op.apply,h1])
  let out := opsRun finish g
  have ho : Exec (opsCode finish) g out 9 := opsCode_exec ..
  have hN : ys.length ≤ N := hlen.trans (CrossPrefixMachine.selected_card ..)
  have hm : RawTraversalMachine.budget n a.edges.length quota ys.length ≤ RawTraversalMachine.budget n a.edges.length quota N := by
    unfold RawTraversalMachine.budget; gcongr
  exact ⟨out,_,BlockExec.seq (.base (.pure hsetup i)) (BlockExec.seq hg (.base (.pure ho i))),by omega,
    by simp [out,finish,opsRun,Op.apply,packet,g33,g36,I],by simp [out,finish,opsRun,Op.apply,g37],rfl⟩

def total (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width) (quota threshold K : ℕ)
    {k l N : ℕ} (scr : Draws a A k l N → Model.Run (Finset ℕ)) (sub : ∀ w, (scr w).value⊆A)
    (h : Hidden G) (w : Draws a A k l N) :=
  let R := (scr w).value
  let hr := (sub w).trans ha
  let I := witnesses a A R hr hd quota threshold w h
  CrossPrefixMachine.total a A ha hd quota threshold scr sub h w+(raw a R I hr quota K h).2

set_option maxRecDepth 200000 in
private theorem reads_tables (seed : Bool) : ∀ j : Fin 49, 38≤j.val → j.val<48 → j∉(CrossPrefixMachine.code seed).writes := by
  cases seed <;> decide

theorem block_exec (seed : Bool) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N t threshold K cap i q : ℕ)
    (hthreshold : seed = false → threshold=t) (h : Hidden G) (tape : ℕ → Fin 2) (s : Store 51) (args : Store 49)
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
  obtain ⟨u,c,hu,hc,u1,u2,u0⟩ := CrossPrefixMachine.block_exec seed a A ha hd hp k l N t threshold cap i q hthreshold h tape
    (s ∘ low (by decide)) args hin hctx hcap ht harcs
  obtain ⟨f,hf,r⟩ := hu.rename _ (low_inj _) s rfl
  have h1 : f 1 = Data.unary v.cap := (congrFun r 1).trans u1
  have h2 : f 2 = Data.bit v.value.isSome := (congrFun r 2).trans u2
  have keep (j : Fin 49) (hj : 38≤j.val) (hj' : j.val<48) : f (low (by decide) j) = args j :=
    (congrFun r j).trans ((hu.frame j (reads_tables seed j hj hj')).trans (hctx j hj hj'))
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
      ((keep 39 (by decide) (by decide)).trans hin.row) ((keep 38 (by decide) (by decide)).trans hin.col)
      ((keep 47 (by decide) (by decide)).trans harcs) ((hf.frame 49 (frame _ _ _ (by decide))).trans hquota)
      ((hf.frame 50 (frame _ _ _ (by decide))).trans hK) ((congrFun r 0).trans (u0 w hv)) h1
    simp only [← show v = path a A hd hp k l N seed tape cap i from rfl,hv,Option.map_some,Option.getD_some] at hf ⊢
    refine ⟨out,1+c+(1+vCost),?_,by unfold budget; omega,h1',h2',?_⟩
    · simpa only [total,Nat.add_assoc] using BlockExec.seq hf (BlockExec.branch_pair (a := .base (.pure .skip)) hok ho)
    · rintro _ ⟨⟩; exact h0

end OptimalSorting.RawPrefixMachine
