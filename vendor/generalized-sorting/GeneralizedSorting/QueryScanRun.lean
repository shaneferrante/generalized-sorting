import GeneralizedSorting.QueryScanLoop

namespace GeneralizedSorting.QueryRAM

def scanBlock : Block 32 := .seq (.base (.pure (.op (.clear 7)))) scanLoopBlock

def scanBudget (N m count : ℕ) : ℕ := count * (testEdgeBudget N + 4 * m + 20) + 3

theorem scanBlock_exec {N m : ℕ} (G : Input N) (edgeAt : Fin m → Query G)
    (samples : List (Fin m)) (oracle : Query G → Bool) (prediction : PairPrediction N)
    (Q : Finset (Fin N × Fin N)) (s : Machine.Store 32)
    (h6 : s 6 = RandomRAM.predictionData prediction)
    (h8 : s 8 = Machine.columnsData (Machine.directedColumns Q))
    (h23 : s 23 = Machine.Data.unary N)
    (h24 : s 24 = Machine.Data.list (samples.map (fun j => Machine.Data.unary j.val)))
    (h25 : s 25 = Machine.queryTableData edgeAt)
    (hz : s 20 = .nil ∧ s 21 = .nil ∧ s 22 = .nil)
    (tape : ℕ → Fin 2) (offset queries : ℕ) :
    let pred := fun i => prediction (edgeAt i).tail (edgeAt i).head
    let result := scanOutcome edgeAt pred oracle samples Q
    ∃ out cost, BlockExec G oracle tape 20 21 22 scanBlock s offset queries out offset
        (queries + scanQueryCount edgeAt pred oracle samples) cost ∧
      out 8 = Machine.columnsData (Machine.directedColumns result.1) ∧
      out 7 = Machine.Data.bit result.2.isSome ∧
      (∀ i, result.2 = some i → out 26 = Machine.Data.unary i.val) ∧
      cost ≤ scanBudget N m samples.length := by
  let a := (Machine.Op.clear (7 : Fin 32)).apply s
  obtain ⟨out, cost, he, ho, hf, hi, hc⟩ := scanLoopBlock_exec G edgeAt samples oracle prediction Q a
    (by simpa [a, Machine.Op.apply] using h6) (by simpa [a, Machine.Op.apply] using h8)
    (by simpa [a, Machine.Op.apply] using h23) (by simpa [a, Machine.Op.apply] using h24)
    (by simpa [a, Machine.Op.apply] using h25) (by simpa [a, Machine.Op.apply] using hz) rfl tape offset queries
  exact ⟨out, 1 + 1 + cost, BlockExec.seq
    (BlockExec.base (RandomRAM.BlockExec.pure (Machine.Exec.op (.clear 7) s) _)) he,
    ho, hf, hi, by dsimp only [scanBudget]; omega⟩

theorem scanBlock_words {N m : ℕ} (G : Input N) [DecidableRel G.Adj] (edgeAt : Fin m → Query G)
    (samples : List (Fin m)) (oracle : Query G → Bool) (prediction : PairPrediction N)
    (Q : Finset (Fin N × Fin N)) (s : Machine.Store 32)
    (h6 : s 6 = RandomRAM.predictionData prediction)
    (h8 : s 8 = Machine.columnsData (Machine.directedColumns Q))
    (h23 : s 23 = Machine.Data.unary N)
    (h24 : s 24 = Machine.Data.list (samples.map (fun j => Machine.Data.unary j.val)))
    (h25 : s 25 = Machine.queryTableData edgeAt)
    (hz : s 20 = .nil ∧ s 21 = .nil ∧ s 22 = .nil)
    (h : Machine.HeapState 32) (hr : Machine.StoreRep h s) (hH : h.heap.Bounded)
    (tape : ℕ → Fin 2) (offset queries : ℕ) :
    let pred := fun i => prediction (edgeAt i).tail (edgeAt i).head
    let result := scanOutcome edgeAt pred oracle samples Q
    let final := Block.wordResult G scanBlock 20 21 22 h (scanBudget N m samples.length) oracle tape offset queries
    final.value.pc.val = scanBlock.codeSize ∧ final.nextBit = offset ∧
      final.queries = queries + scanQueryCount edgeAt pred oracle samples ∧
      ∃ heap out, RAM.WordRep (RAM.encodeHeap heap) final.value.state ∧ Machine.StoreRep heap out ∧
        out 8 = Machine.columnsData (Machine.directedColumns result.1) ∧
        out 7 = Machine.Data.bit result.2.isSome ∧
        (∀ i, result.2 = some i → out 26 = Machine.Data.unary i.val) := by
  obtain ⟨out, cost, he, ho, hf, hi, hc⟩ := scanBlock_exec G edgeAt samples oracle prediction Q s
    h6 h8 h23 h24 h25 hz tape offset queries
  obtain ⟨hp, ht, hq, heap, hw, hro⟩ := he.compile_words (by decide) h hr hH (scanBudget N m samples.length) hc
  exact ⟨hp, ht, hq, heap, out, hw, hro, ho, hf, hi⟩

end GeneralizedSorting.QueryRAM
