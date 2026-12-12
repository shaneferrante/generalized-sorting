import GeneralizedSorting.FrozenTestSemantics
import GeneralizedSorting.RamReadData
import GeneralizedSorting.RamWordCost

namespace GeneralizedSorting.QueryRAM

def FrozenInput {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : PairPrediction N) (Q : Finset (Fin N × Fin N))
    (R confidence : ℕ) (fallback : Fin m) (s : Machine.Store 58) : Prop :=
  s 19 = Machine.Data.unary m ∧ s 20 = Machine.Data.unary R ∧
  s 21 = Machine.Data.unary confidence ∧ s 22 = Machine.Data.unary fallback.val ∧
  s 32 = RandomRAM.predictionData prediction ∧
  s 34 = Machine.columnsData (Machine.directedColumns Q) ∧
  s 49 = Machine.Data.unary N ∧ s 51 = Machine.queryTableData edgeAt

def frozenWordRun {N : ℕ} (G : Input N) [DecidableRel G.Adj] (m R confidence : ℕ)
    (h : Machine.HeapState 58) (oracle : Query G → Bool) (tape : ℕ → Fin 2) (offset queries : ℕ) :=
  frozenBlock.wordResult G 46 47 48 h (frozenBudget N m R confidence) oracle tape offset queries

theorem frozenWord_correct {N m : ℕ} (G : Input N) [DecidableRel G.Adj] (edgeAt : Fin m → Query G)
    (oracle : Query G → Bool) (prediction : PairPrediction N) (Q : Finset (Fin N × Fin N))
    (R confidence : ℕ) (fallback : Fin m) (s : Machine.Store 58)
    (hi : FrozenInput edgeAt prediction Q R confidence fallback s)
    (h : Machine.HeapState 58) (hr : Machine.StoreRep h s) (hH : h.heap.Bounded)
    (tape : ℕ → Fin 2) (offset queries : ℕ) :
    let result := ((frozenSpec edgeAt prediction oracle Q R confidence fallback).run tape offset).1
    let final := frozenWordRun G m R confidence h oracle tape offset queries
    final.value.pc.val = frozenBlock.codeSize ∧
      final.nextBit = offset + Machine.testSampleBits m R confidence ∧
      final.queries = queries + scanQueryCount edgeAt (fun i => prediction (edgeAt i).tail (edgeAt i).head) oracle
        ((RandomRAM.testListProgram m R confidence fallback).run tape offset).1 ∧
      final.queries ≤ queries + Machine.testSampleCount R confidence ∧
      ∃ heap out, RAM.WordRep (RAM.encodeHeap heap) final.value.state ∧ Machine.StoreRep heap out ∧
        out 34 = Machine.columnsData (Machine.directedColumns result.1) ∧
        out 33 = Machine.Data.bit result.2.isSome ∧
        (∀ i, result.2 = some i → out 52 = Machine.Data.unary i.val) := by
  obtain ⟨out, cost, he, ho34, ho33, ho52, hc⟩ := frozenBlock_exec G edgeAt oracle prediction Q R confidence fallback s
    hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2.1 hi.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2
    tape offset queries
  obtain ⟨hp, ht, hq, heap, hw, hro⟩ := he.compile_words (by decide) h hr hH (frozenBudget N m R confidence) hc
  have hqle := scanQueryCount_le edgeAt (fun i => prediction (edgeAt i).tail (edgeAt i).head) oracle
    ((RandomRAM.testListProgram m R confidence fallback).run tape offset).1
  rw [RandomRAM.testListProgram_length] at hqle
  refine ⟨hp, ht, hq, ?_, heap, out, hw, hro, ?_, ?_, ?_⟩
  · dsimp only [frozenWordRun]
    rw [hq]
    omega
  · simpa only [frozenSpec_run] using ho34
  · simpa only [frozenSpec_run] using ho33
  · simpa only [frozenSpec_run] using ho52

theorem representedWord_readData {R w : ℕ} (heap : Machine.HeapState R) (s : Machine.Store R)
    (word : RAM.WordState (R + 1) w) (hw : RAM.WordRep (RAM.encodeHeap heap) word)
    (hr : Machine.StoreRep heap s) (r : Fin R) (fuel : ℕ) (hf : (s r).nodes ≤ fuel) :
    word.readData fuel (word.regs r.castSucc) = s r := by
  rw [RAM.WordRep.readData _ _ hw, hw.1]
  exact RAM.storeRep_readData heap s hr r fuel hf

def frozenOutputData {N m : ℕ} (result : TestOutput N m) : Machine.Data :=
  .pair (Machine.columnsData (Machine.directedColumns result.1))
    (.pair (Machine.Data.bit result.2.isSome)
      (match result.2 with | none => .nil | some i => Machine.Data.unary i.val))

/-- Bounded semantic observation of returned pointers, not free serialization. -/
def frozenWordObserve {w : ℕ} (N m : ℕ) (state : RAM.WordState 59 w) : Machine.Data :=
  let flag := state.readData 1 (state.regs 33)
  .pair (state.readData (N * (2 * N + 1)) (state.regs 34))
    (.pair flag (if flag = .nil then .nil else state.readData m (state.regs 52)))

def frozenWordClean {w : ℕ} (state : RAM.WordState 59 w) : Bool :=
  decide (state.readData 1 (state.regs 33) = .nil)

theorem frozenWord_observe {N m : ℕ} (G : Input N) [DecidableRel G.Adj] (edgeAt : Fin m → Query G)
    (oracle : Query G → Bool) (prediction : PairPrediction N) (Q : Finset (Fin N × Fin N))
    (R confidence : ℕ) (fallback : Fin m) (s : Machine.Store 58)
    (hi : FrozenInput edgeAt prediction Q R confidence fallback s)
    (h : Machine.HeapState 58) (hr : Machine.StoreRep h s) (hH : h.heap.Bounded)
    (tape : ℕ → Fin 2) (offset queries : ℕ) :
    let result := ((frozenSpec edgeAt prediction oracle Q R confidence fallback).run tape offset).1
    let final := frozenWordRun G m R confidence h oracle tape offset queries
    frozenWordObserve N m final.value.state = frozenOutputData result ∧
      frozenWordClean final.value.state = result.2.isNone := by
  let result := ((frozenSpec edgeAt prediction oracle Q R confidence fallback).run tape offset).1
  obtain ⟨_, _, _, _, heap, out, hw, hro, ho34, ho33, ho52⟩ :=
    frozenWord_correct G edgeAt oracle prediction Q R confidence fallback s hi h hr hH tape offset queries
  have hn34 : (out 34).nodes ≤ N * (2 * N + 1) := by
    rw [ho34]
    have hh := Machine.columnsData_nodes (Machine.directedColumns result.1) N (by
      intro col hcol
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hcol
      simp [Machine.columnBits_length])
    simpa only [Machine.directedColumns_length] using hh
  have hn33 : (out 33).nodes ≤ 1 := by
    rw [ho33]
    cases result.2.isSome <;> simp [Machine.Data.bit, Machine.Data.nodes]
  let final := frozenWordRun G m R confidence h oracle tape offset queries
  have hv34 : final.value.state.readData (N * (2 * N + 1)) (final.value.state.regs 34) =
      Machine.columnsData (Machine.directedColumns result.1) :=
    (representedWord_readData heap out _ hw hro 34 _ hn34).trans ho34
  have hv33 : final.value.state.readData 1 (final.value.state.regs 33) = Machine.Data.bit result.2.isSome :=
    (representedWord_readData heap out _ hw hro 33 _ hn33).trans ho33
  change frozenWordObserve N m final.value.state = frozenOutputData result ∧
    frozenWordClean final.value.state = result.2.isNone
  cases hx : result.2 with
  | none => simp [frozenWordObserve, frozenOutputData, frozenWordClean, hv34, hv33, hx, Machine.Data.bit]
  | some i =>
    have hv52 : final.value.state.readData m (final.value.state.regs 52) = Machine.Data.unary i.val :=
      (representedWord_readData heap out _ hw hro 52 m (by rw [ho52 i hx, Machine.Data.unary_nodes]; omega)).trans (ho52 i hx)
    simp [frozenWordObserve, frozenOutputData, frozenWordClean, hv34, hv33, hv52, hx, Machine.Data.bit]

theorem frozenWord_weighted_bound (N m R confidence : ℕ) (h : Machine.HeapState 58) :
    RAM.weightedInstructionBudget (RAM.wordWidth (frozenBlock.compilationBound h (frozenBudget N m R confidence)))
      (8 * frozenBudget N m R confidence) ≤
    8 * frozenPolynomial N m R confidence *
      (h.heap.length + 8 * frozenPolynomial N m R confidence + frozenBlock.codeSize + 62) := by
  have hp := frozenBudget_polynomial N m R confidence
  have hl := Nat.log2_le_self (frozenBlock.compilationBound h (frozenBudget N m R confidence))
  unfold RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul (Nat.mul_le_mul_left 8 hp)
  dsimp [Block.compilationBound] at hl ⊢
  omega

end GeneralizedSorting.QueryRAM
