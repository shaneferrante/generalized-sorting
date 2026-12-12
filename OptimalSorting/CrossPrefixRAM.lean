import OptimalSorting.CrossPrefixMachine

namespace OptimalSorting.CrossPrefixMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine PairDrawMachine PairSampling SamplerPairMachine SearchProgram.Layout FirstWitnessMachine
variable {n : ℕ} {G : Graph n}

def wordResult (seed : Bool) (h : Hidden G) (heap : HeapState 49) (m D k l N t threshold cap : ℕ)
    (tape : ℕ → Fin 2) (i q : ℕ) :=
  (code seed).wordResult (Repair.graph G) 0 1 13 heap (budget seed n m D k l N t threshold cap)
    (fun z => z.answer (Repair.hidden h)) tape i q

def size (n m D N passSize : ℕ) :=
  OrderedCrossMachine.tableSize n m N + N*(2*n*D+1)+2*m+passSize+3

theorem packet_nodes (a : Incidences.Array G) (A R : Finset ℕ) (ha : A⊆a.allSlots) (hr : R⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N quota threshold : ℕ) (w : Draws a A k l N) (h : Hidden G)
    (args : Store 49) (hin : Args a A k l N args) :
    (packet a A R hr hd hp quota threshold w h).nodes ≤ size n a.edges.length a.width N (passes a A hd hp k l N).outputSize := by
  let I := witnesses a A R hr hd quota threshold w h
  have hrows := WitnessFilterMachine.selected_nodes a A R hr false quota threshold hd w.2.1.1 w.2.1.2 h
  have htable := OrderedCrossMachine.table_nodes a R I hr ((selected_subset ..).trans hr) false quota h
  have hI : I.card ≤ N := selected_card ..
  have hsize : OrderedCrossMachine.tableSize n a.edges.length I.card ≤ OrderedCrossMachine.tableSize n a.edges.length N := by
    unfold OrderedCrossMachine.tableSize CrossTableMachine.tableSize; dsimp only; gcongr
  have hmask := OrdinaryMachine.mask_nodes a R
  have hdata := (passes_checked a A ha hd hp k l N args hin).output w.2
  change 1+(OrderedCrossMachine.result a R I hr false quota h).nodes+
    (1+(Data.list ((sortRows I).map Data.unary)).nodes+(1+(liveMask a R).nodes+_)) ≤ _
  change (Data.list ((sortRows I).map Data.unary)).nodes ≤ _ at hrows
  unfold size; omega

theorem word_result (seed : Bool) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N t threshold cap i q : ℕ)
    (hthreshold : seed = false → threshold=t) (h : Hidden G) (tape : ℕ → Fin 2) (s args : Store 49)
    (hin : Args a A k (length seed l) N args) (hctx : Context args s) (hcap : s 1 = Data.unary cap)
    (ht : args 46 = Data.unary threshold) (harcs : args 47 = SplitMachine.arcs a)
    (heap : HeapState 49) (hs : StoreRep heap s) (hh : heap.heap.Bounded) :
    let v := path a A hd hp k l N seed tape cap i
    let scr := screen a A ha hd t k l N h seed
    let sub := screen_sub a A ha hd t k l N h seed
    let m := a.edges.length
    let r := wordResult seed h heap m a.width k l N t threshold cap tape i q
    let depth := size n m a.width N (passes a A hd hp k (length seed l) N).outputSize
    r.value.pc.val = (code seed).codeSize ∧ r.nextBit = v.next ∧
      r.queries = q+(v.value.map (total a A ha hd (2*t) threshold scr sub h)).getD 0 ∧
      r.value.state.readData v.cap (r.value.state.regs 1) = Data.unary v.cap ∧
      r.value.state.readData 1 (r.value.state.regs 2) = Data.bit v.value.isSome ∧
      ∀ w, v.value = some w → r.value.state.readData depth (r.value.state.regs 0) =
        packet a A (scr w).value ((sub w).trans ha) hd hp (2*t) threshold w h := by
  obtain ⟨out,c,ho,hc,h1,h2,h0⟩ := block_exec seed a A ha hd hp k l N t threshold cap i q hthreshold h tape s args hin hctx hcap ht harcs
  obtain ⟨hpc,hi,hq,g,hg,hrep⟩ := ho.compile_words (by decide) heap hs hh _ hc
  have hbit (flag : Bool) : (Data.bit flag).nodes ≤ 1 := by cases flag <;> decide
  refine ⟨hpc,hi,hq,(representedWord_readData g out _ hg hrep 1 _ (by rw [h1,Data.unary_nodes])).trans h1,
    (representedWord_readData g out _ hg hrep 2 _ (h2 ▸ hbit _)).trans h2,?_⟩
  intro w hw
  let R := (screen a A ha hd t k l N h seed w).value
  let hr := (screen_sub a A ha hd t k l N h seed w).trans ha
  have hout := h0 w hw
  exact (representedWord_readData g out _ hg hrep 0 _ (hout ▸ packet_nodes a A R ha hr hd hp k (length seed l) N (2*t) threshold w h args hin)).trans hout

def afterCross (p : SearchProgram.Layout G) (I : Finset ℕ) (K : ℕ) (known : ℕ → Finset ℕ) :=
  let C := I.image p.col
  let ys := (p.view known).topo I C C.card
  p.raw K (.done none) (fun S => p.replay known I S S.card ∅ ∅ (fun labels => .done (some ⟨S,labels⟩))) ys ∅ ∅
    (α := Option SearchProgram.Layout.Report)

theorem search_run (p : SearchProgram.Layout G) (I : Finset ℕ) (K : ℕ) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    let next := Model.run h bits (afterCross p I K (CrossTableMachine.learned p I h)) i
    Model.run h bits (p.search I K) i = ⟨next.value,next.queries+p.crossCost (I.image p.row) (sortRows (I.image p.col)),next.bits⟩ := by
  exact p.cross_run h bits i (I.image p.row) (afterCross p I K) (sortRows (I.image p.col)) (fun _ => ∅)

def following (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (hd : 0<a.width)
    (quota threshold K : ℕ) {k l N : ℕ} (w : Draws a A k l N) (I : Finset ℕ) (known : ℕ → Finset ℕ) :=
  let p := a.layout R hr false quota
  (afterCross p I K known).bind fun
  | none => .done none
  | some x =>
    let U := a.remainder R false quota x
    let hU := (a.remainder_subset R false quota x).trans hr
    (a.masked U (padding n a.width) hU true quota threshold K (WitnessFilterMachine.maskFamily a A true hd w.2.2.1)
      (fun j => WitnessMachine.item n a.width (w.2.2.2 j))).bind fun
      | none => .done none
      | some y => .done (some (a.remainder U true quota y))

theorem following_run (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (hd : 0<a.width)
    (quota threshold K : ℕ) {k l N : ℕ} (w : Draws a A k l N) (I : Finset ℕ) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    let next := Model.run h bits (following a A R hr hd quota threshold K w I (CrossTableMachine.learned (a.layout R hr false quota) I h)) i
    Model.run h bits (FirstWitnessMachine.following a A R hr hd quota threshold K w I) i =
      ⟨next.value,comparisons a R I hr quota+next.queries,next.bits⟩ := by
  dsimp only
  simp only [following,FirstWitnessMachine.following,Model.run_bind,search_run]
  congr 1
  unfold comparisons
  ac_rfl

/-- On every tape, the two call variants agree through all first-pass
cross comparisons and the minimum-source topological order. The success
payload retains that order, the known rows and the remaining traversal inputs. -/
theorem cross_refinement (seed : Bool) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N t threshold K cap i q : ℕ)
    (hthreshold : seed = false → threshold=t) (h : Hidden G) (bits : ℕ → Bool) (rescue : Model.Program G (Option (Finset ℕ)))
    (s args : Store 49) (hin : Args a A k (length seed l) N args) (hctx : Context args s) (hcap : s 1 = Data.unary cap)
    (ht : args 46 = Data.unary threshold) (harcs : args 47 = SplitMachine.arcs a)
    (heap : HeapState 49) (hs : StoreRep heap s) (hh : heap.heap.Bounded) :
    let v := path a A hd hp k l N seed (SamplerWork.coinTape bits) cap i
    let scr := screen a A ha hd t k l N h seed
    let sub := screen_sub a A ha hd t k l N h seed
    let m := a.edges.length
    let r := wordResult seed h heap m a.width k l N t threshold cap (SamplerWork.coinTape bits) i q
    let z := Model.run h bits (FairCompiler.compile rescue (call a A ha hd hp k l N t threshold K seed) cap) i
    let depth := size n m a.width N (passes a A hd hp k (length seed l) N).outputSize
    r.value.pc.val = (code seed).codeSize ∧ r.nextBit = v.next ∧
      r.value.state.readData v.cap (r.value.state.regs 1) = Data.unary v.cap ∧
      r.value.state.readData 1 (r.value.state.regs 2) = Data.bit v.value.isSome ∧
      match v.value with
      | none =>
        let next := Model.run h bits rescue r.nextBit
        r.queries = q ∧ z.value = next.value ∧ z.queries = next.queries ∧ i+z.bits = r.nextBit+next.bits
      | some w =>
        let R := (scr w).value
        let I := FirstWitnessMachine.witnesses a A R ((sub w).trans ha) hd (2*t) threshold w h
        let next := Model.run h (fun _ => false) (following a A R ((sub w).trans ha) hd (2*t) threshold K w I (CrossTableMachine.learned (a.layout R ((sub w).trans ha) false (2*t)) I h)) 0
        r.value.state.readData depth (r.value.state.regs 0) = packet a A R ((sub w).trans ha) hd hp (2*t) threshold w h ∧
          z.value = next.value ∧ q+z.queries = r.queries+next.queries ∧ i+z.bits = r.nextBit := by
  let tape := SamplerWork.coinTape bits
  let v := path a A hd hp k l N seed tape cap i
  let scr := screen a A ha hd t k l N h seed
  obtain ⟨hpc,hi,hq,h1,h2,h0⟩ := word_result seed a A ha hd hp k l N t threshold cap i q hthreshold h tape s args hin hctx hcap ht harcs heap hs hh
  have hz := source_run seed a A ha hd hp k l N t threshold K cap i hthreshold h bits rescue args hin
  have hge : i≤v.next := by
    cases seed with
    | false => exact (ordinary_checked a A ha hd hp k l N args hin).advances tape cap i
    | true => exact (SeedDraw.seeded_checked a A ha hd hp k l N args hin).advances tape cap i
  refine ⟨hpc,hi,h1,h2,?_⟩
  dsimp only at hz ⊢
  rw [hi,hz,hq]
  simp only [← show v = path a A hd hp k l N seed (SamplerWork.coinTape bits) cap i from rfl,
    ← show v = path a A hd hp k l N seed tape cap i from rfl]
  cases hv : v.value with
  | none =>
    simp only [Option.map_none,Option.getD_none,Nat.add_zero,true_and]
    omega
  | some w =>
    have he := remainder_run a A (scr w).value ha (screen_sub a A ha hd t k l N h seed w) hd hp (2*t) threshold K w h (fun _ => false) 0
    simp only [Option.map_some,Option.getD_some,total,totalCost,Nat.add_zero]
    rw [he,following_run]
    exact ⟨h0 w hv,rfl,by dsimp only [scr]; omega,by omega⟩

end OptimalSorting.CrossPrefixMachine
