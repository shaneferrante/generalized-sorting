import OptimalSorting.FirstWitnessRAM

namespace OptimalSorting.FirstWitnessMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine PairDrawMachine PairSampling SamplerPairMachine SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

def wordResult (seed : Bool) (h : Hidden G) (heap : HeapState 49) (m D k l N t threshold cap : ℕ)
    (tape : ℕ → Fin 2) (i q : ℕ) :=
  (append (screenBlock seed)).wordResult (Repair.graph G) 0 1 13 heap (budget seed n m D k l N t threshold cap)
    (fun z => z.answer (Repair.hidden h)) tape i q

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
    let size := N*(2*n*a.width+1)+2*m+(passes a A hd hp k (length seed l) N).outputSize+2
    r.value.pc.val = (append (screenBlock seed)).codeSize ∧ r.nextBit = v.next ∧
      r.queries = q+(v.value.map (totalCost a A ha hd (2*t) scr sub h)).getD 0 ∧
      r.value.state.readData v.cap (r.value.state.regs 1) = Data.unary v.cap ∧
      r.value.state.readData 1 (r.value.state.regs 2) = Data.bit v.value.isSome ∧
      ∀ w, v.value = some w → r.value.state.readData size (r.value.state.regs 0) =
        output a A (scr w).value ((sub w).trans ha) hd hp (2*t) threshold w h := by
  obtain ⟨out,c,ho,hc,h1,h2,h0⟩ := block_exec seed a A ha hd hp k l N t threshold cap i q hthreshold h tape s args hin hctx hcap ht harcs
  obtain ⟨hpc,hi,hq,g,hg,hrep⟩ := ho.compile_words (by decide) heap hs hh _ hc
  have hbit (flag : Bool) : (Data.bit flag).nodes ≤ 1 := by cases flag <;> decide
  refine ⟨hpc,hi,hq,(representedWord_readData g out _ hg hrep 1 _ (by rw [h1,Data.unary_nodes])).trans h1,
    (representedWord_readData g out _ hg hrep 2 _ (h2 ▸ hbit _)).trans h2,?_⟩
  intro w hw
  have hout := h0 w hw
  let R := (screen a A ha hd t k l N h seed w).value
  have hrows := WitnessFilterMachine.selected_nodes a A R ((screen_sub a A ha hd t k l N h seed w).trans ha) false
    (2*t) threshold hd w.2.1.1 w.2.1.2 h
  have hmask := OrdinaryMachine.mask_nodes a R
  have hdata := (passes_checked a A ha hd hp k (length seed l) N args hin).output w.2
  refine (representedWord_readData g out _ hg hrep 0 _ ?_).trans hout
  rw [hout]; simp only [output,witnesses,packet,Data.nodes]
  dsimp only [R] at hmask hrows; omega

def following (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (hd : 0<a.width)
    (quota threshold K : ℕ) {k l N : ℕ} (w : Draws a A k l N) (I : Finset ℕ) : Model.Program G (Option (Finset ℕ)) :=
  ((a.layout R hr false quota).search I K).bind fun
  | none => .done none
  | some x =>
    let U := a.remainder R false quota x
    let hU := (a.remainder_subset R false quota x).trans hr
    (a.masked U (padding n a.width) hU true quota threshold K (WitnessFilterMachine.maskFamily a A true hd w.2.2.1)
      (fun j => WitnessMachine.item n a.width (w.2.2.2 j))).bind fun
      | none => .done none
      | some y => .done (some (a.remainder U true quota y))

theorem remainder_run (a : Incidences.Array G) (A R : Finset ℕ) (ha : A⊆a.allSlots) (hR : R⊆A) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (quota threshold K : ℕ) {k l N : ℕ} (w : Draws a A k l N)
    (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    let z := Model.run h bits (a.sampledPair (R ∩ A) (padding n a.width) (inter_subset_right.trans ha) quota threshold K
      (Array.blankTape _ k hd) ((passes a A hd hp k l N).interpret w.2)) i
    let hr := hR.trans ha
    let next := Model.run h bits (following a A R hr hd quota threshold K w (witnesses a A R hr hd quota threshold w h)) i
    z = ⟨next.value,visits a A R hr hd quota w h+next.queries,next.bits⟩ := by
  have he := WitnessFilterMachine.maskDraws_run (a.layout R (hR.trans ha) false quota) h bits i R (a.columnSlot R (hR.trans ha) false quota)
    threshold (WitnessFilterMachine.maskFamily a A false hd w.2.1.1) (fun J => (a.layout R (hR.trans ha) false quota).search J K)
    (WitnessFilterMachine.samples w.2.1.2) ∅
  have hw : sampleList (fun x => WitnessMachine.item n a.width (w.2.1.2 x)) = WitnessFilterMachine.samples w.2.1.2 := by
    simp [WitnessFilterMachine.samples,sampleList,WitnessMachine.item_val]
  dsimp only
  have replaceSet (U V : Finset ℕ) (hU : U⊆a.allSlots) (hV : V⊆a.allSlots) (eq : U=V) :
      a.sampledPair U (padding n a.width) hU quota threshold K (Array.blankTape _ k hd) ((passes a A hd hp k l N).interpret w.2) =
      a.sampledPair V (padding n a.width) hV quota threshold K (Array.blankTape _ k hd) ((passes a A hd hp k l N).interpret w.2) := by
    subst V; rfl
  rw [replaceSet (R ∩ A) R _ (hR.trans ha) (inter_eq_left.mpr hR)]
  simp only [Array.sampledPair,Array.pair,Array.masked,Model.run_bind,following,passes,pair,
    PairSampling.pass,columns,witnesses,PairSampling.witnesses,hw,WitnessFilterMachine.maskFamily] at *
  rw [he]
  simp only [visits,WitnessFilterMachine.selected,WitnessFilterMachine.maskFamily]
  congr 1
  exact Nat.add_assoc .. 

end OptimalSorting.FirstWitnessMachine
