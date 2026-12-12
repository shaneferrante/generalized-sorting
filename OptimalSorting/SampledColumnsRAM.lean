import OptimalSorting.SampledColumnsMachine

namespace OptimalSorting.SampledColumnsMachine
open Model Incidences Finset SampleCount GeneralizedSorting GeneralizedSorting.Machine RandomRAM
open PhysicalCellMachine SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

theorem ofFn_nodes {k : ℕ} (f : Fin k → Data) (B : ℕ) (hb : ∀ j, (f j).nodes ≤ B) :
    (Data.list (List.ofFn f)).nodes ≤ k*(B+1) := by
  simpa only [List.map_ofFn,List.length_ofFn,Function.comp_id] using
    list_nodes_bound (List.ofFn (fun j : Fin k => j)) f B (fun j _ => hb j)

theorem tape_nodes {d k : ℕ} (C : Finset ℕ) (w : Tape C.card (Tape k (Fin d))) :
    (tapes C w).nodes ≤ C.card*(k*(d+1)+1) := by
  apply ofFn_nodes
  intro j
  apply ofFn_nodes
  intro z; rw [Data.unary_nodes]; exact (w j z).isLt.le

theorem labels_nodes (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool) :
    (Data.list (labels a R rev)).nodes ≤ SplitMachine.outputSize n a.edges.length := by
  apply (list_nodes_bound (sortRows (a.columns R rev)) Data.unary ((n+a.edges.length+1)^2) ?_).trans
  · simp only [sortRows,length_sort,SplitMachine.outputSize]
    exact Nat.mul_le_mul_right _ (card_bound a R hr rev)
  · intro y hy; obtain ⟨j,hj,rfl⟩ := mem_image.mp ((mem_sort _).mp hy : y ∈ a.columns R rev)
    rw [Data.unary_nodes]; exact SplitMachine.identifier_bound a _ (mem_range.mp (hr hj))

def wordResult (heap : HeapState 36) (n m D k cap : ℕ) (tape : ℕ → Fin 2) (i : ℕ) :=
  sample.wordResult heap (budget n m D k cap) tape i

theorem word_result (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool) (k cap i : ℕ)
    (tape : ℕ → Fin 2) (s : Store 36) (hin : Inputs a R rev k cap s)
    (heap : HeapState 36) (hs : StoreRep heap s) (hh : heap.heap.Bounded) :
    let C := a.columns R rev
    let m := a.edges.length
    let v := ColumnDraw.groups a.width k tape C.card cap i
    let r := wordResult heap n m a.width k cap tape i
    r.1.pc.val = sample.codeSize ∧ r.2 = v.next ∧
      r.1.state.readData (cap+m*k) (r.1.state.regs 15) = Data.unary v.cap ∧
      r.1.state.readData 1 (r.1.state.regs 18) = Data.bit v.value.isSome ∧
      r.1.state.readData (SplitMachine.outputSize n m) (r.1.state.regs 35) = Data.list (labels a R rev) ∧
      ∀ w, v.value = some w → r.1.state.readData (m*(k*(a.width+1)+1)) (r.1.state.regs 29) = tapes C w := by
  obtain ⟨b,c,he,hc,h15,h18,h35,h29⟩ := sample_exec a R hr rev k cap i tape s hin
  obtain ⟨hp,hi,out,hw,hr'⟩ := he.compile_words heap hs hh _ hc
  have hm := card_bound a R hr rev
  have hcap : (b 15).nodes ≤ cap+a.edges.length*k := by
    rw [h15,Data.unary_nodes]
    exact (ColumnDraw.cap_bound ..).trans (Nat.add_le_add_left (Nat.mul_le_mul_right k hm) cap)
  have hb (flag : Bool) : (Data.bit flag).nodes ≤ 1 := by cases flag <;> decide
  refine ⟨hp,hi,(QueryRAM.representedWord_readData out b _ hw hr' 15 _ hcap).trans h15,
    (QueryRAM.representedWord_readData out b _ hw hr' 18 _ (h18 ▸ hb _)).trans h18,
    (QueryRAM.representedWord_readData out b _ hw hr' 35 _ (h35 ▸ labels_nodes a R hr rev)).trans h35,?_⟩
  intro w hv
  have heq := h29 w hv
  exact (QueryRAM.representedWord_readData out b _ hw hr' 29 _ (heq ▸
    (tape_nodes _ w).trans (Nat.mul_le_mul_right _ hm))).trans heq

/-- Both outputs of the sampler (success and rescue) agree with compilation
in front of an arbitrary continuation of the actual column-family draw. -/
theorem columns_refinement {β : Type} (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (hd : 0 < a.width) (k cap i : ℕ) (h : Hidden G) (bits : ℕ → Bool) (rescue : Model.Program G β)
    (finish : ((a.columns R rev) → Tape k (Fin a.width)) → FiniteProgram G β)
    (s : Store 36) (hin : Inputs a R rev k cap s) (heap : HeapState 36) (hs : StoreRep heap s) (hh : heap.heap.Bounded) :
    let C := a.columns R rev
    let m := a.edges.length
    let r := wordResult heap n m a.width k cap (SamplerWork.coinTape bits) i
    let z := Model.run h bits (FairCompiler.compile rescue
      ((FiniteProgram.columnsDraw C ((FiniteProgram.slot a.width hd).vector k)).bind finish) cap) i
    let allowance := (r.1.state.readData (cap+m*k) (r.1.state.regs 15)).nodes
    let ok := r.1.state.readData 1 (r.1.state.regs 18)
    let stored := r.1.state.readData (m*(k*(a.width+1)+1)) (r.1.state.regs 29)
    (ok = Data.bit false ∧
      let next := Model.run h bits rescue r.2
      z = ⟨next.value,next.queries,r.2-i+next.bits⟩) ∨
    (ok = Data.bit true ∧ ∃ family : C → Tape k (Fin a.width),
      stored = Data.list ((sortRows C).map fun y => OrdinaryMachine.tapeData
        (Independent.extend C family (Incidences.Array.blankTape _ k hd) y)) ∧
      let next := Model.run h bits (FairCompiler.compile rescue (finish family) allowance) r.2
      z = ⟨next.value,next.queries,r.2-i+next.bits⟩) := by
  let C := a.columns R rev
  let v := ColumnDraw.groups a.width k (SamplerWork.coinTape bits) C.card cap i
  obtain ⟨_,hi,hcap,hok,_,hout⟩ := word_result a R hr rev k cap i (SamplerWork.coinTape bits) s hin heap hs hh
  have hz := ColumnDraw.compile_columns hd C h bits rescue k cap i finish
  dsimp only at hz ⊢
  rw [hi,hcap,hok,Data.unary_nodes,hz]
  cases hv : v.value with
  | none =>
    left
    exact ⟨rfl,rfl⟩
  | some w =>
    right
    exact ⟨rfl,ColumnDraw.asFamily C w,(hout w hv).trans (tapes_eq ..),rfl⟩

theorem weighted_budget (n m D k cap : ℕ) (heap : HeapState 36) :
    let b := budget n m D k cap
    RAM.weightedInstructionBudget (RAM.wordWidth (sample.compilationBound heap b)) (7*b) ≤
      7*b*(heap.heap.length+7*b+sample.codeSize+40) := by
  dsimp only; unfold RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul_left
  have hh := Nat.log2_le_self (sample.compilationBound heap (budget n m D k cap))
  dsimp only [Block.compilationBound] at hh ⊢
  omega

end OptimalSorting.SampledColumnsMachine
