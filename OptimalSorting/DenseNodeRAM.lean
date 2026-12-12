import OptimalSorting.DenseNodeMachine

namespace OptimalSorting.DenseNodeMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open CallTrace Polynomial
variable {n : ℕ} {G : Graph n}

theorem edges_nodes (F : Finset (Edge G)) : (edges F).nodes≤n^2*(2*n+2) := by
  have one (e : Edge G) (_he : e∈edgeList F) : (OrderArcMachine.edgeData e).nodes≤2*n+1 := by
    have := e.val.1.isLt; have := e.val.2.isLt
    simp only [OrderArcMachine.edgeData,SplitMachine.arcData,Data.nodes,Data.unary_nodes]; omega
  have hh := list_nodes_bound (edgeList F) OrderArcMachine.edgeData (2*n+1) one
  rw [edges_eq,PredictionOutputMachine.edge_data]
  change (Data.list _).nodes≤_
  apply hh.trans
  rw [edgeList_length]
  exact Nat.mul_le_mul_right _ (Partial.edge_count F)

theorem word_refinement (caps heaps : Polynomial ℕ) : ∃ fuel time : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n}
    (F : Finset (Edge G)) (S : Finset (Arc n)) (pred : Edge G → Bool) (_hp : ∀ e∈F, decide (e.val∈S)=pred e)
    (cut q M cap i asks : ℕ) (_hq : q≤(2*(n+1))^7) (_hM : M≤(2*(n+1))^7) (_hc : cap≤caps.eval n)
    (h : Hidden G) (bits : ℕ → Bool) (s : Store 76) (_hs : Inputs F S cut q M cap s) (heap : HeapState 76)
    (_rep : StoreRep heap s) (_hh : heap.heap.Bounded) (_hlen : heap.heap.length≤heaps.eval n),
    let v := result F pred cut q M cap i h bits
    let r := code.wordResult (Repair.graph G) 0 1 13 heap (fuel.eval n) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) i asks
    Traces (DenseNode.nodeFilter pred cut q M F) h bits cap i v ∧ r.value.pc.val=code.codeSize ∧
      r.nextBit=v.next ∧ r.queries=asks+v.queries ∧
      RAM.weightedInstructionBudget (RAM.wordWidth (code.compilationBound heap (fuel.eval n))) (8*fuel.eval n) ≤ time.eval n ∧
      r.value.state.readData v.cap (r.value.state.regs 1)=Data.unary v.cap ∧
      r.value.state.readData 1 (r.value.state.regs 2)=Data.bit v.value.isSome ∧
      ∀ Y, v.value=some Y → r.value.state.readData (n^2*(2*n+2)) (r.value.state.regs 0)=edges Y := by
  obtain ⟨P,hP⟩ := code_exec caps
  refine ⟨P,8*P*(heaps+8*P+C (code.codeSize+80)),?_⟩
  intro n G F S pred hp cut q M cap i asks hq hM hc h bits s hs heap rep hh hlen
  obtain ⟨law,_,t,c,ht,hcost,ret⟩ := hP F S pred hp cut q M cap i asks hq hM hc h bits s hs
  obtain ⟨pc,hi,hq',g,hg,hr⟩ := ht.compile_words (by decide) heap rep hh _ hcost
  have hb (b : Bool) : (Data.bit b).nodes≤1 := by cases b <;> decide
  refine ⟨@law,pc,hi,hq',?_,(representedWord_readData g t _ hg hr 1 _ (by rw [ret.cap,Data.unary_nodes])).trans ret.cap,
    (representedWord_readData g t _ hg hr 2 _ (ret.success ▸ hb _)).trans ret.success,?_⟩
  · simp only [eval_mul,eval_add,eval_C,eval_ofNat]
    unfold RAM.weightedInstructionBudget RAM.wordWidth
    apply Nat.mul_le_mul_left
    have hl := Nat.log2_le_self (code.compilationBound heap (P.eval n))
    dsimp only [Block.compilationBound] at hl ⊢; omega
  · intro Y hy
    have he := ret.value Y hy
    exact (representedWord_readData g t _ hg hr 0 _ (he ▸ edges_nodes Y)).trans he

end OptimalSorting.DenseNodeMachine
