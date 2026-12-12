import OptimalSorting.PreparationMachine
import OptimalSorting.DenseNodeRAM

namespace OptimalSorting.PreparationMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open CallTrace Polynomial
variable {n : ℕ} {G : Graph n}

theorem word_refinement (caps rounds heaps : Polynomial ℕ) : ∃ fuel time : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n}
    (F : Finset (Edge G)) (cut k cap i asks : ℕ) (_hc : cap≤caps.eval n) (_hk : k≤rounds.eval n)
    (h : Hidden G) (bits : ℕ → Bool) (s : Store 82) (_hn : s 76=Data.unary n) (_hf : s 77=DenseNodeMachine.edges F)
    (_cap : s 79=Data.unary cap) (_cut : s 80=Data.unary cut) (_count : s 81=Data.unary k)
    (heap : HeapState 82) (_rep : StoreRep heap s) (_hh : heap.heap.Bounded) (_hlen : heap.heap.length≤heaps.eval n),
    let v := result F cut k cap i h bits
    let r := code.wordResult (Repair.graph G) 0 1 13 heap (fuel.eval n) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) i asks
    Traces (Preparation.prepare F cut k) h bits cap i (v.map OrdinaryRoundMachine.decode) ∧ r.value.pc.val=code.codeSize ∧
      r.nextBit=v.next ∧ r.queries=asks+v.queries ∧
      RAM.weightedInstructionBudget (RAM.wordWidth (code.compilationBound heap (fuel.eval n))) (8*fuel.eval n) ≤ time.eval n ∧
      r.value.state.readData v.cap (r.value.state.regs 79)=Data.unary v.cap ∧
      r.value.state.readData 1 (r.value.state.regs 2)=Data.bit v.value.isSome ∧
      ∀ z, v.value=some z → r.value.state.readData (n^2*(2*n+2)) (r.value.state.regs 77)=DenseNodeMachine.edges z.1 ∧
        r.value.state.readData (n*(2*n+1)) (r.value.state.regs 78)=EdgeMatrixMachine.matrix z.2 := by
  obtain ⟨P,hP⟩ := code_exec caps rounds
  refine ⟨P,8*P*(heaps+8*P+C (code.codeSize+86)),?_⟩
  intro n G F cut k cap i asks hc hk h bits s hn hf hcap hcut hcount heap rep hh hlen
  obtain ⟨law,_,_,t,c,ht,hcost,ret,_,_⟩ := hP F cut k cap i asks hc hk h bits s hn hf hcap hcut hcount
  obtain ⟨pc,hi,hq,g,hg,hr⟩ := ht.compile_words (by decide) heap rep hh _ hcost
  have hb (b : Bool) : (Data.bit b).nodes≤1 := by cases b <;> decide
  have t79 : t 79=Data.unary (result F cut k cap i h bits).cap := ret.cap
  have t2 : t 2=Data.bit (result F cut k cap i h bits).value.isSome := ret.flag
  refine ⟨@law,pc,hi,hq,?_,(representedWord_readData g t _ hg hr 79 _ (by rw [t79,Data.unary_nodes])).trans t79,
    (representedWord_readData g t _ hg hr 2 _ (t2 ▸ hb _)).trans t2,?_⟩
  · simp only [eval_mul,eval_add,eval_C,eval_ofNat]
    unfold RAM.weightedInstructionBudget RAM.wordWidth
    apply Nat.mul_le_mul_left
    have hl := Nat.log2_le_self (code.compilationBound heap (P.eval n))
    dsimp only [Block.compilationBound] at hl ⊢; omega
  · intro z hz
    obtain ⟨t77,t78⟩ := ret.value z hz
    change t 77=_ at t77; change t 78=_ at t78
    have hm := columnsData_nodes (directedColumns z.2) n (by
      intro col hc; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc; simp [columnBits_length])
    rw [directedColumns_length] at hm
    exact ⟨(representedWord_readData g t _ hg hr 77 _ (t77 ▸ DenseNodeMachine.edges_nodes _)).trans t77,
      (representedWord_readData g t _ hg hr 78 _ (t78 ▸ hm)).trans t78⟩

theorem finish_program (F : Finset (Edge G)) : Schedule.finishPhase F=Preparation.prepare F (2^32*Phases.L n) (Phases.finishCount (Phases.L n)) := by
  rw [Schedule.finishPhase,RoundLoopMachine.rounds_eq,RoundLoopMachine.prepare_eq]
  rfl

end OptimalSorting.PreparationMachine
