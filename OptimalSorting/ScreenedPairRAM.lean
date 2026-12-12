import OptimalSorting.ScreenedPairMachine

namespace OptimalSorting.ScreenedPairMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine PairDrawMachine PairSampling SamplerPairMachine SearchProgram.Layout FirstWitnessMachine
variable {n : ℕ} {G : Graph n}

def wordResult (seed : Bool) (h : Hidden G) (heap : HeapState 64) (m D k l N t threshold cap : ℕ)
    (tape : ℕ → Fin 2) (i q : ℕ) :=
  (code seed).wordResult (Repair.graph G) 0 1 13 heap (budget seed n m D k l N t threshold cap)
    (fun z => z.answer (Repair.hidden h)) tape i q

theorem encode_nodes (a : Incidences.Array G) (o : Option (Finset ℕ)) :
    (SearchPassMachine.encode a o).nodes ≤ 2*a.edges.length+1 := by
  cases o with
  | none => exact Nat.zero_le _
  | some U =>
    have h := OrdinaryMachine.mask_nodes a U
    simp only [SearchPassMachine.encode,Option.elim,Data.nodes]
    omega

/-- On each fair tape the word machine returns the complete pair's result and
charges its exact comparisons. On a rejected draw, the rescue continuation
starts at the machine's next unread bit. -/
theorem pair_refinement (seed : Bool) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N t threshold K cap i q : ℕ)
    (hthreshold : seed = false → threshold=t) (h : Hidden G) (bits : ℕ → Bool) (rescue : Model.Program G (Option (Finset ℕ)))
    (s : Store 64) (args : Store 49) (hin : Args a A k (length seed l) N args) (hctx : Context args (s ∘ low (by decide)))
    (hcap : s 1 = Data.unary cap) (ht : args 46 = Data.unary threshold) (harcs : args 47 = SplitMachine.arcs a)
    (hquota : s 49 = Data.unary (2*t)) (hK : s 50 = Data.unary K)
    (heap : HeapState 64) (hs : StoreRep heap s) (hh : heap.heap.Bounded) :
    let v := path a A hd hp k l N seed (SamplerWork.coinTape bits) cap i
    let r := wordResult seed h heap a.edges.length a.width k l N t threshold cap (SamplerWork.coinTape bits) i q
    let z := Model.run h bits (FairCompiler.compile rescue (call a A ha hd hp k l N t threshold K seed) cap) i
    r.value.pc.val = (code seed).codeSize ∧ r.nextBit = v.next ∧
      r.value.state.readData v.cap (r.value.state.regs 1) = Data.unary v.cap ∧
      r.value.state.readData 1 (r.value.state.regs 2) = Data.bit v.value.isSome ∧
      match v.value with
      | none =>
        let next := Model.run h bits rescue r.nextBit
        r.queries = q ∧ z.value = next.value ∧ z.queries = next.queries ∧ i+z.bits = r.nextBit+next.bits
      | some _ =>
        r.value.state.readData (2*a.edges.length+1) (r.value.state.regs 0) = SearchPassMachine.encode a z.value ∧
          r.queries = q+z.queries ∧ i+z.bits = r.nextBit := by
  let tape := SamplerWork.coinTape bits
  let v := path a A hd hp k l N seed tape cap i
  let scr := screen a A ha hd t k l N h seed
  obtain ⟨out,c,ho,hc,h1,h2,h0⟩ := block_exec seed a A ha hd hp k l N t threshold K cap i q hthreshold h tape s args hin hctx hcap ht harcs hquota hK
  obtain ⟨hpc,hi,hq,g,hg,hrep⟩ := ho.compile_words (by decide) heap hs hh _ hc
  have hbit (flag : Bool) : (Data.bit flag).nodes ≤ 1 := by cases flag <;> decide
  have hz := FirstWitnessMachine.source_run seed a A ha hd hp k l N t threshold K cap i hthreshold h bits rescue args hin
  have hge : i≤v.next := by
    cases seed with
    | false => exact (ordinary_checked a A ha hd hp k l N args hin).advances tape cap i
    | true => exact (SeedDraw.seeded_checked a A ha hd hp k l N args hin).advances tape cap i
  refine ⟨hpc,hi,(representedWord_readData g out _ hg hrep 1 _ (by rw [h1,Data.unary_nodes])).trans h1,
    (representedWord_readData g out _ hg hrep 2 _ (h2 ▸ hbit _)).trans h2,?_⟩
  dsimp only at hz ⊢
  unfold wordResult
  rw [hi,hz,hq]
  simp only [← show v = path a A hd hp k l N seed (SamplerWork.coinTape bits) cap i from rfl,
    ← show v = path a A hd hp k l N seed tape cap i from rfl]
  cases hv : v.value with
  | none =>
    simp only [Option.map_none,Option.getD_none,Nat.add_zero,true_and]
    omega
  | some w =>
    have he := PairedPassMachine.source_run a A (scr w).value ha (screen_sub a A ha hd t k l N h seed w) hd hp
      (2*t) threshold K w h (fun _ => false) 0
    simp only [Option.map_some,Option.getD_some,Nat.add_zero]
    rw [he]
    have hout := h0 w hv
    exact ⟨(representedWord_readData g out _ hg hrep 0 _ (hout ▸ encode_nodes a _)).trans hout,rfl,by omega⟩

end OptimalSorting.ScreenedPairMachine
