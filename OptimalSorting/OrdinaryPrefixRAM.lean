import OptimalSorting.OrdinaryPrefixMachine

namespace OptimalSorting.OrdinaryPrefixMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine PairDrawMachine PairSampling SamplerPairMachine FiniteProgram
variable {n : ℕ} {G : Graph n}

abbrev Draws (a : Incidences.Array G) (R : Finset ℕ) (k l N : ℕ) :=
  Tape (a.columns R false).card (Tape l (Fin a.width)) ×
  ((Tape (a.columns R false).card (Tape k (Fin a.width)) × Tape N (Fin (WitnessMachine.domain n a.width))) ×
   (Tape (a.columns R true).card (Tape k (Fin a.width)) × Tape N (Fin (WitnessMachine.domain n a.width))))

def rest (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (t K k l N : ℕ) (w : Draws a R k l N) (U : Finset ℕ) :=
  a.sampledPair (U ∩ R) (padding n a.width) (inter_subset_right.trans hr) (2*t) t K
    (Array.blankTape _ k hd) ((passes a R hd hp k l N).interpret w.2)

theorem call_run (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N t K cap i : ℕ) (h : Hidden G) (bits : ℕ → Bool)
    (rescue : Model.Program G (Option (Finset ℕ))) (args : Store 49) (hin : Args a R k l N args) :
    let b := ordinary a R hd hp k l N
    let v := b.path (SamplerWork.coinTape bits) cap i
    let z := match v.value with
      | none => Model.run h bits rescue v.next
      | some w =>
        let s := Model.run h (fun _ => false) (screen a R hr hd t l w.1) 0
        let z := Model.run h (fun _ => false) (rest a R hr hd hp t K k l N w s.value) 0
        ⟨z.value,s.queries+z.queries,0⟩
    Model.run h bits (FairCompiler.compile rescue (a.ordinaryCall R (padding n a.width) hr hp t K k N l hd) cap) i =
      ⟨z.value,z.queries,v.next-i+z.bits⟩ := by
  let b := ordinary a R hd hp k l N
  let v := b.path (SamplerWork.coinTape bits) cap i
  let sc := fun z => a.ordinaryScreen R hr (2*t) t (Independent.extend (a.columns R false) z (Array.blankTape _ l hd))
  let finish := fun z => ofFixed (fun _ => false) (a.screenedPair (C := a.columns R false) (B := a.columns R true) (N := N) sc R (padding n a.width) hr (2*t) t K
    (Array.blankTape _ k hd) z) 0
  have hz := (ordinary_checked a R hr hd hp k l N args hin).agrees h bits rescue finish cap i
  change Model.run h bits (FairCompiler.compile rescue (b.program.bind finish) cap) i = _
  rw [hz]
  cases hv : v.value with
  | none => rfl
  | some w =>
    let s := Model.run h (fun _ => false) (screen a R hr hd t l w.1) 0
    have hb : s.bits = 0 := (a.ordinaryScreen_run h (fun _ => false) 0 R hr (2*t) t _).2.2
    simp only [finish,SampledCoarseMachine.compiled_fixed,Array.screenedPair,run_bind,Nat.zero_add]
    rw [show (Model.run h (fun _ => false) (sc ((ordinary a R hd hp k l N).interpret w).1) 0).bits = 0 from hb]
    rfl

def wordResult (h : Hidden G) (heap : HeapState 49) (m D k l N t cap : ℕ) (tape : ℕ → Fin 2) (i q : ℕ) :=
  block.wordResult (Repair.graph G) 0 1 13 heap (budget n m D k l N t cap) (fun z => z.answer (Repair.hidden h)) tape i q

theorem word_result (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (hd : 0 < a.width)
    (hp : (padding n a.width).Nonempty) (k l N t cap i q : ℕ) (h : Hidden G) (tape : ℕ → Fin 2)
    (s args : Store 49) (hin : Args a R k l N args) (hctx : Context args s) (hcap : s 1 = Data.unary cap)
    (ht : args 46 = Data.unary t) (harcs : args 47 = SplitMachine.arcs a)
    (heap : HeapState 49) (hs : StoreRep heap s) (hh : heap.heap.Bounded) :
    let b := ordinary a R hd hp k l N
    let v := b.path tape cap i
    let m := a.edges.length
    let r := wordResult h heap m a.width k l N t cap tape i q
    let p := passes a R hd hp k l N
    let result := fun w => Model.run h (fun _ => false) (screen a R hr hd t l w) 0
    r.value.pc.val = block.codeSize ∧ r.nextBit = v.next ∧ r.queries = q+(v.value.map fun w => (result w.1).queries).getD 0 ∧
      r.value.state.readData (cap+b.draws) (r.value.state.regs 1) = Data.unary v.cap ∧
      r.value.state.readData 1 (r.value.state.regs 2) = Data.bit v.value.isSome ∧
      ∀ w, v.value = some w → r.value.state.readData (2*m+p.outputSize+1) (r.value.state.regs 0) =
        .pair (liveMask a (result w.1).value) (p.encode w.2) := by
  let b := ordinary a R hd hp k l N
  obtain ⟨f,c,hf,hc,h1,h2,h0⟩ := block_exec a R hr hd hp k l N t cap i q h tape s args hin hctx hcap ht harcs
  obtain ⟨hpc,hb,hq,out,hw,hrep⟩ := hf.compile_words (by decide) heap hs hh _ hc
  have hbound := (ordinary_checked a R hr hd hp k l N args hin).cap tape cap i
  have hbit (flag : Bool) : (Data.bit flag).nodes ≤ 1 := by cases flag <;> decide
  refine ⟨hpc,hb,hq,(representedWord_readData out f _ hw hrep 1 _ (by rw [h1,Data.unary_nodes]; exact hbound)).trans h1,
    (representedWord_readData out f _ hw hrep 2 _ (h2 ▸ hbit _)).trans h2,?_⟩
  intro w hv
  have he := h0 w hv
  have hpay := (passes_checked a R hr hd hp k l N args hin).output w.2
  refine (representedWord_readData out f _ hw hrep 0 _ ?_).trans he
  rw [he,Data.nodes]
  have hm := OrdinaryMachine.mask_nodes a (Model.run h (fun _ => false) (screen a R hr hd t l w.1) 0).value
  dsimp only
  omega

/-- The actual ordinary call and its machine prefix agree until rescue or the
first search. The mask and both passes' tapes are packed together on success. -/
theorem ordinary_refinement (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (hd : 0 < a.width)
    (hp : (padding n a.width).Nonempty) (k l N t K cap i q : ℕ) (h : Hidden G) (bits : ℕ → Bool)
    (rescue : Model.Program G (Option (Finset ℕ))) (s args : Store 49) (hin : Args a R k l N args)
    (hctx : Context args s) (hcap : s 1 = Data.unary cap) (ht : args 46 = Data.unary t) (harcs : args 47 = SplitMachine.arcs a)
    (heap : HeapState 49) (hs : StoreRep heap s) (hh : heap.heap.Bounded) :
    let m := a.edges.length
    let r := wordResult h heap m a.width k l N t cap (SamplerWork.coinTape bits) i q
    let z := Model.run h bits (FairCompiler.compile rescue (a.ordinaryCall R (padding n a.width) hr hp t K k N l hd) cap) i
    let success := r.value.state.readData 1 (r.value.state.regs 2)
    let p := passes a R hd hp k l N
    (success = Data.bit false ∧ r.queries = q ∧
      let next := Model.run h bits rescue r.nextBit
      z.value = next.value ∧ z.queries = next.queries ∧ i+z.bits = r.nextBit+next.bits) ∨
    (success = Data.bit true ∧ ∃ w : Draws a R k l N,
      let scr := Model.run h (fun _ => false) (screen a R hr hd t l w.1) 0
      let next := Model.run h (fun _ => false) (rest a R hr hd hp t K k l N w scr.value) 0
      r.value.state.readData (2*m+p.outputSize+1) (r.value.state.regs 0) = .pair (liveMask a scr.value) (p.encode w.2) ∧
        z.value = next.value ∧ r.queries = q+scr.queries ∧ q+z.queries = r.queries+next.queries ∧ i+z.bits = r.nextBit) := by
  let b := ordinary a R hd hp k l N
  let tape := SamplerWork.coinTape bits
  let v := b.path tape cap i
  obtain ⟨_,hi,hq,_,hok,hout⟩ := word_result a R hr hd hp k l N t cap i q h tape s args hin hctx hcap ht harcs heap hs hh
  have hz := call_run a R hr hd hp k l N t K cap i h bits rescue args hin
  have hge : i ≤ v.next := (ordinary_checked a R hr hd hp k l N args hin).advances tape cap i
  dsimp only at hz ⊢
  rw [hi,hq,hok,hz]
  simp only [← show v = (ordinary a R hd hp k l N).path tape cap i from rfl,
    ← show v = (ordinary a R hd hp k l N).path (SamplerWork.coinTape bits) cap i from rfl]
  cases hv : v.value with
  | none =>
    left; simp only [Option.isSome_none,Option.map_none,Option.getD_none,Nat.add_zero,true_and]
    omega
  | some w =>
    right
    exact ⟨rfl,w,hout w hv,rfl,rfl,Nat.add_assoc .. |>.symm,by change i+(v.next-i+0) = v.next; omega⟩

theorem weighted_budget (heap : HeapState 49) (n m D k l N t cap : ℕ) :
    let b := budget n m D k l N t cap
    RAM.weightedInstructionBudget (RAM.wordWidth (block.compilationBound heap b)) (8*b) ≤
      8*b*(heap.heap.length+8*b+block.codeSize+53) := by
  dsimp only; unfold RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul_left
  have hh := Nat.log2_le_self (block.compilationBound heap (budget n m D k l N t cap))
  dsimp only [Block.compilationBound] at hh ⊢
  omega

end OptimalSorting.OrdinaryPrefixMachine
