import OptimalSorting.ReportPrefixMachine

namespace OptimalSorting.ReportPrefixMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine PairDrawMachine PairSampling SamplerPairMachine SearchProgram.Layout FirstWitnessMachine
variable {n : ℕ} {G : Graph n}

def wordResult (seed : Bool) (h : Hidden G) (heap : HeapState 53) (m D k l N t threshold cap : ℕ)
    (tape : ℕ → Fin 2) (i q : ℕ) :=
  (code seed).wordResult (Repair.graph G) 0 1 13 heap (budget seed n m D k l N t threshold cap)
    (fun z => z.answer (Repair.hidden h)) tape i q

def size (n m D N passSize : ℕ) := 2+ReplayReportMachine.size n m N+RawPrefixMachine.size n m D N passSize

theorem packet_nodes (a : Incidences.Array G) (A R : Finset ℕ) (ha : A⊆a.allSlots) (hr : R⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N quota threshold K : ℕ) (w : Draws a A k l N) (h : Hidden G)
    (args : Store 49) (hin : Args a A k l N args) :
    (packet a A R hr hd hp quota threshold K w h).nodes ≤ size n a.edges.length a.width N (passes a A hd hp k l N).outputSize := by
  let I := witnesses a A R hr hd quota threshold w h
  have hI : I⊆a.allSlots := (CrossPrefixMachine.selected_subset ..).trans hr
  have hN : I.card≤N := CrossPrefixMachine.selected_card ..
  have hsize : (encode (result a R I hr quota K h).1).nodes ≤ 1+ReplayReportMachine.size n a.edges.length N := by
    cases hz : (RawPrefixMachine.raw a R I hr quota K h).1 with
    | none => simp [result,hz,report,encode,Option.elim,Data.nodes]
    | some S =>
      have hh := ReplayReportMachine.report_nodes a R I S hr hI false (raw_subset a R I hr quota K h S hz) quota h
      have hm : ReplayReportMachine.size n a.edges.length I.card ≤ ReplayReportMachine.size n a.edges.length N := by
        unfold ReplayReportMachine.size; gcongr
      simpa [result,hz,report,encode,Option.elim,Data.nodes] using hh.trans hm
  have hp' := RawPrefixMachine.packet_nodes a A R ha hr hd hp k l N quota threshold K w h args hin
  change 1+(encode (result a R I hr quota K h).1).nodes+_ ≤ _
  unfold size; omega

theorem word_result (seed : Bool) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N t threshold K cap i q : ℕ)
    (hthreshold : seed = false → threshold=t) (h : Hidden G) (tape : ℕ → Fin 2) (s : Store 53) (args : Store 49)
    (hin : Args a A k (length seed l) N args) (hctx : Context args (s ∘ low (by decide))) (hcap : s 1 = Data.unary cap)
    (ht : args 46 = Data.unary threshold) (harcs : args 47 = SplitMachine.arcs a) (hquota : s 49 = Data.unary (2*t)) (hK : s 50 = Data.unary K)
    (heap : HeapState 53) (hs : StoreRep heap s) (hh : heap.heap.Bounded) :
    let v := path a A hd hp k l N seed tape cap i
    let scr := screen a A ha hd t k l N h seed
    let sub := screen_sub a A ha hd t k l N h seed
    let m := a.edges.length
    let r := wordResult seed h heap m a.width k l N t threshold cap tape i q
    let depth := size n m a.width N (passes a A hd hp k (length seed l) N).outputSize
    r.value.pc.val = (code seed).codeSize ∧ r.nextBit = v.next ∧
      r.queries = q+(v.value.map (total a A ha hd (2*t) threshold K scr sub h)).getD 0 ∧
      r.value.state.readData v.cap (r.value.state.regs 1) = Data.unary v.cap ∧
      r.value.state.readData 1 (r.value.state.regs 2) = Data.bit v.value.isSome ∧
      ∀ w, v.value = some w → r.value.state.readData depth (r.value.state.regs 0) =
        packet a A (scr w).value ((sub w).trans ha) hd hp (2*t) threshold K w h := by
  obtain ⟨out,c,ho,hc,h1,h2,h0⟩ := block_exec seed a A ha hd hp k l N t threshold K cap i q hthreshold h tape s args hin hctx hcap ht harcs hquota hK
  obtain ⟨hpc,hi,hq,g,hg,hrep⟩ := ho.compile_words (by decide) heap hs hh _ hc
  have hbit (flag : Bool) : (Data.bit flag).nodes ≤ 1 := by cases flag <;> decide
  refine ⟨hpc,hi,hq,(representedWord_readData g out _ hg hrep 1 _ (by rw [h1,Data.unary_nodes])).trans h1,
    (representedWord_readData g out _ hg hrep 2 _ (h2 ▸ hbit _)).trans h2,?_⟩
  intro w hw
  let R := (screen a A ha hd t k l N h seed w).value
  let hr := (screen_sub a A ha hd t k l N h seed w).trans ha
  have hout := h0 w hw
  exact (representedWord_readData g out _ hg hrep 0 _ (hout ▸ packet_nodes a A R ha hr hd hp k (length seed l) N (2*t) threshold K w h args hin)).trans hout

theorem after_run (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (quota : ℕ) (selected : Option (Finset ℕ))
    (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    let p := a.layout R hr false quota
    let z := report a R I hr quota h selected
    Model.run h bits (RawPrefixMachine.afterRaw p I (CrossTableMachine.learned p I h) selected) i = ⟨z.1,z.2,0⟩ := by
  cases selected with
  | none => rfl
  | some S =>
    simp only [RawPrefixMachine.afterRaw,Option.elim,report,CanonicalReplay.trace_run,Model.run,Nat.add_zero]
    rfl

def following (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (hd : 0<a.width)
    (quota threshold K : ℕ) {k l N : ℕ} (w : Draws a A k l N) (r : Option SearchProgram.Layout.Report) : Model.Program G (Option (Finset ℕ)) :=
  match r with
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
    let p := a.layout R hr false quota
    let z := result a R I hr quota K h
    let next := Model.run h bits (following a A R hr hd quota threshold K w z.1) i
    Model.run h bits (RawPrefixMachine.following a A R hr hd quota threshold K w I (CrossTableMachine.learned p I h)
      (RawPrefixMachine.raw a R I hr quota K h).1) i = ⟨next.value,z.2+next.queries,next.bits⟩ := by
  dsimp only
  simp only [RawPrefixMachine.following,Model.run_bind,after_run,Nat.add_zero,Nat.zero_add]
  rfl

theorem report_refinement (seed : Bool) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N t threshold K cap i q : ℕ)
    (hthreshold : seed = false → threshold=t) (h : Hidden G) (bits : ℕ → Bool) (rescue : Model.Program G (Option (Finset ℕ)))
    (s : Store 53) (args : Store 49) (hin : Args a A k (length seed l) N args) (hctx : Context args (s ∘ low (by decide))) (hcap : s 1 = Data.unary cap)
    (ht : args 46 = Data.unary threshold) (harcs : args 47 = SplitMachine.arcs a) (hquota : s 49 = Data.unary (2*t)) (hK : s 50 = Data.unary K)
    (heap : HeapState 53) (hs : StoreRep heap s) (hh : heap.heap.Bounded) :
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
        let next := Model.run h (fun _ => false) (following a A R ((sub w).trans ha) hd (2*t) threshold K w (result a R I ((sub w).trans ha) (2*t) K h).1) 0
        r.value.state.readData depth (r.value.state.regs 0) = packet a A R ((sub w).trans ha) hd hp (2*t) threshold K w h ∧
          z.value = next.value ∧ q+z.queries = r.queries+next.queries ∧ i+z.bits = r.nextBit := by
  let tape := SamplerWork.coinTape bits
  let v := path a A hd hp k l N seed tape cap i
  let scr := screen a A ha hd t k l N h seed
  obtain ⟨hpc,hi,hq,h1,h2,h0⟩ := word_result seed a A ha hd hp k l N t threshold K cap i q hthreshold h tape s args hin hctx hcap ht harcs hquota hK heap hs hh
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
    simp only [Option.map_some,Option.getD_some,total,RawPrefixMachine.total,CrossPrefixMachine.total,totalCost,Nat.add_zero]
    rw [he,CrossPrefixMachine.following_run,RawPrefixMachine.following_run,following_run]
    exact ⟨h0 w hv,rfl,by dsimp only [scr]; omega,by omega⟩

end OptimalSorting.ReportPrefixMachine
