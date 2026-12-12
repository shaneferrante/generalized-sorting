import OptimalSorting.DensePredictorMachine

namespace OptimalSorting.DensePredictorMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open CallTrace Polynomial
variable {n : ℕ} {G : Graph n}

/-- The complete Section 7 predictor, including its integer schedule and both
recursive children, on a bounded-word machine. -/
theorem word_refinement (caps heaps : Polynomial ℕ) : ∃ fuel time : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n}
    (F : Finset (Edge G)) (_hn : 2≤n) (cap i asks : ℕ) (_hc : cap≤caps.eval n)
    (h : Hidden G) (bits : ℕ → Bool) (s : Store 93) (_h76 : s 76=Data.unary n) (_h77 : s 77=DenseNodeMachine.edges F)
    (_h79 : s 79=Data.unary cap) (heap : HeapState 93) (_rep : StoreRep heap s) (_hh : heap.heap.Bounded) (_hlen : heap.heap.length≤heaps.eval n),
    let r := code.wordResult (Repair.graph G) 0 1 13 heap (fuel.eval n) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) i asks
    ∃ v : Result (OrdinaryRoundMachine.State G), Traces (DenseBlock.densePredictor F) h bits cap i (v.map OrdinaryRoundMachine.decode) ∧
      r.value.pc.val=code.codeSize ∧ r.nextBit=v.next ∧ r.queries=asks+v.queries ∧
      RAM.weightedInstructionBudget (RAM.wordWidth (code.compilationBound heap (fuel.eval n))) (8*fuel.eval n) ≤ time.eval n ∧
      r.value.state.readData v.cap (r.value.state.regs 79)=Data.unary v.cap ∧ r.value.state.readData 1 (r.value.state.regs 2)=Data.bit v.value.isSome ∧
      ∀ z, v.value=some z → r.value.state.readData (n^2*(2*n+2)) (r.value.state.regs 77)=DenseNodeMachine.edges z.1 ∧
        r.value.state.readData (n*(2*n+1)) (r.value.state.regs 78)=EdgeMatrixMachine.matrix z.2 := by
  obtain ⟨P,hP⟩ := code_exec caps
  refine ⟨P,8*P*(heaps+8*P+C (code.codeSize+97)),?_⟩
  intro n G F hn cap i asks hc h bits s h76 h77 h79 heap rep hh hlen
  obtain ⟨v,law,_,_,t,c,ht,hcost,ret⟩ := hP F hn cap i asks hc h bits s h76 h77 h79
  obtain ⟨pc,hi,hq,g,hg,hr⟩ := ht.compile_words (by decide) heap rep hh _ hcost
  have hb (b : Bool) : (Data.bit b).nodes≤1 := by cases b <;> decide
  refine ⟨v,@law,pc,hi,hq,?_,(representedWord_readData g t _ hg hr 79 _ (by rw [ret.cap,Data.unary_nodes])).trans ret.cap,
    (representedWord_readData g t _ hg hr 2 _ (ret.flag ▸ hb _)).trans ret.flag,?_⟩
  · simp only [eval_mul,eval_add,eval_C,eval_ofNat]; unfold RAM.weightedInstructionBudget RAM.wordWidth
    apply Nat.mul_le_mul_left; have hl := Nat.log2_le_self (code.compilationBound heap (P.eval n))
    dsimp only [Block.compilationBound] at hl ⊢; omega
  · intro z hz
    obtain ⟨f,p⟩ := ret.output z hz
    have hm := columnsData_nodes (directedColumns z.2) n (by
      intro col hc; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc; simp [columnBits_length])
    rw [directedColumns_length] at hm
    exact ⟨(representedWord_readData g t _ hg hr 77 _ (f ▸ DenseNodeMachine.edges_nodes _)).trans f,
      (representedWord_readData g t _ hg hr 78 _ (p ▸ hm)).trans p⟩

end OptimalSorting.DensePredictorMachine
