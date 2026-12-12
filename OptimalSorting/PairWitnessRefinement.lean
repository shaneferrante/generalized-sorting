import OptimalSorting.FirstWitnessRefinement

namespace OptimalSorting.FirstWitnessMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine PairDrawMachine PairSampling SamplerPairMachine SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

def call (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N t threshold K : ℕ) (seed : Bool) :=
  if seed then a.seededCall A (padding n a.width) ha hp t threshold K k N l hd
  else a.ordinaryCall A (padding n a.width) ha hp t K k N l hd

theorem source_run (seed : Bool) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N t threshold K cap i : ℕ) (hthreshold : seed = false → threshold=t)
    (h : Hidden G) (bits : ℕ → Bool) (rescue : Model.Program G (Option (Finset ℕ))) (args : Store 49)
    (hin : Args a A k (length seed l) N args) :
    let v := path a A hd hp k l N seed (SamplerWork.coinTape bits) cap i
    let scr := screen a A ha hd t k l N h seed
    let z := match v.value with
      | none => Model.run h bits rescue v.next
      | some w =>
        let s := scr w
        let r := Model.run h (fun _ => false) (a.sampledPair (s.value ∩ A) (padding n a.width)
          (inter_subset_right.trans ha) (2*t) threshold K (Array.blankTape _ k hd) ((passes a A hd hp k (length seed l) N).interpret w.2)) 0
        ⟨r.value,s.queries+r.queries,0⟩
    Model.run h bits (FairCompiler.compile rescue (call a A ha hd hp k l N t threshold K seed) cap) i =
      ⟨z.value,z.queries,v.next-i+z.bits⟩ := by
  cases seed with
  | false =>
    obtain rfl := hthreshold rfl
    have hh := OrdinaryPrefixMachine.call_run a A ha hd hp k l N threshold K cap i h bits rescue args hin
    cases hv : ((ordinary a A hd hp k l N).path (SamplerWork.coinTape bits) cap i).value <;>
      simpa only [path,screen,length,call,Bool.false_eq_true,if_false,OrdinaryPrefixMachine.rest,hv] using hh
  | true =>
    have hh := SeedPrefixMachine.call_run a A ha hd hp k l N t threshold K cap i h bits rescue args hin
    cases hv : ((SeedDraw.seeded a A hd hp k l N).path (SamplerWork.coinTape bits) cap i).value <;>
      simpa only [path,screen,length,call,if_true,SeedPrefixMachine.rest,hv] using hh

/-- One execution samples all five families, screens, and forms the first
witness set. The remaining computation starts at the cross-edge search.
The equality accounts for rescue as well as every repeated comparison. -/
theorem pair_refinement (seed : Bool) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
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
    let size := N*(2*n*a.width+1)+2*m+(passes a A hd hp k (length seed l) N).outputSize+2
    r.value.pc.val = (append (screenBlock seed)).codeSize ∧ r.nextBit = v.next ∧
      r.value.state.readData v.cap (r.value.state.regs 1) = Data.unary v.cap ∧
      r.value.state.readData 1 (r.value.state.regs 2) = Data.bit v.value.isSome ∧
      match v.value with
      | none =>
        let next := Model.run h bits rescue r.nextBit
        r.queries = q ∧ z.value = next.value ∧ z.queries = next.queries ∧ i+z.bits = r.nextBit+next.bits
      | some w =>
        let R := (scr w).value
        let I := witnesses a A R ((sub w).trans ha) hd (2*t) threshold w h
        let next := Model.run h (fun _ => false) (following a A R ((sub w).trans ha) hd (2*t) threshold K w I) 0
        r.value.state.readData size (r.value.state.regs 0) = output a A R ((sub w).trans ha) hd hp (2*t) threshold w h ∧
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
    simp only [Option.map_some,Option.getD_some,totalCost,Nat.add_zero]
    rw [he]
    exact ⟨h0 w hv,rfl,by dsimp only [scr]; omega,by omega⟩

end OptimalSorting.FirstWitnessMachine
