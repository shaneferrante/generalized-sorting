import GeneralizedSorting.QueryKnowledge
import GeneralizedSorting.MachineTestPrediction

namespace GeneralizedSorting.QueryRAM

/-- Actual one-edge frozen-test body. The prediction table remains fixed;
every oracle answer updates the public knowledge matrix. -/
def testEdgeBlock : Block 24 := .seq (.base (.pure Machine.testPredictionCode))
  (.seq knowledgeQueryBlock (.base (.pure Machine.testDisagreementCode)))

def testEdgeBudget (N : ℕ) : ℕ := 8 * N ^ 2 + 46 * N + 87

theorem testEdgeBlock_exec {N : ℕ} (G : Input N) (q : Query G) (oracle : Query G → Bool)
    (prediction : PairPrediction N) (Q : Finset (Fin N × Fin N)) (s : Machine.Store 24)
    (h6 : s 6 = RandomRAM.predictionData prediction)
    (h8 : s 8 = Machine.columnsData (Machine.directedColumns Q))
    (h13 : s 13 = Machine.Data.unary q.tail.val) (h14 : s 14 = Machine.Data.unary q.head.val)
    (h23 : s 23 = Machine.Data.unary N)
    (hz : s 20 = .nil ∧ s 21 = .nil ∧ s 22 = .nil) (tape : ℕ → Fin 2) (offset queries : ℕ) :
    ∃ out cost, BlockExec G oracle tape 20 21 22 testEdgeBlock s offset queries out offset (queries + 1) cost ∧
      out 8 = Machine.columnsData (Machine.directedColumns (insert (answerArc q (oracle q)) Q)) ∧
      out 7 = Machine.Data.bit (decide (oracle q ≠ prediction q.tail q.head)) ∧
      out 13 = s 13 ∧ out 14 = s 14 ∧ out 6 = s 6 ∧ cost ≤ testEdgeBudget N := by
  obtain ⟨a, ha, ha7, ha6⟩ := Machine.testPredictionCode_exec prediction q.tail q.head s h6 h13 h14 h23
  have ha13 := (ha.frame 13 (by decide)).trans h13
  have ha14 := (ha.frame 14 (by decide)).trans h14
  have haz : a 20 = .nil ∧ a 21 = .nil ∧ a 22 = .nil :=
    ⟨(ha.frame 20 (by decide)).trans hz.1, (ha.frame 21 (by decide)).trans hz.2.1,
      (ha.frame 22 (by decide)).trans hz.2.2⟩
  obtain ⟨b, cb, hb, hb8, hb13, hb14, hb18, hcb⟩ := knowledgeQueryBlock_exec G q oracle Q a
    ((ha.frame 8 (by decide)).trans h8) ha13 ha14 haz tape offset queries
  have hb7 := (hb.frame 7 (by decide)).trans ha7
  obtain ⟨out, cc, hc, hc7, hcc⟩ := Machine.testDisagreementCode_exec
    (oracle q) (prediction q.tail q.head) b hb18 hb7
  refine ⟨out, 1 + (Machine.graphAccessCost N q.tail.val q.head.val + 10) + (1 + cb + cc),
    BlockExec.seq (BlockExec.base (RandomRAM.BlockExec.pure ha _))
      (BlockExec.seq hb (BlockExec.base (RandomRAM.BlockExec.pure hc _))),
    (hc.frame 8 (by decide)).trans hb8, hc7, ?_, ?_, ?_, ?_⟩
  · exact (hc.frame 13 (by decide)).trans (hb13.trans (ha.frame 13 (by decide)))
  · exact (hc.frame 14 (by decide)).trans (hb14.trans (ha.frame 14 (by decide)))
  · exact (hc.frame 6 (by decide)).trans ((hb.frame 6 (by decide)).trans ha6)
  · have hh := Machine.graphAccessCost_bound q.tail q.head
    dsimp only [testEdgeBudget, knowledgeQueryBudget] at *
    omega

theorem testEdge_words {N : ℕ} (G : Input N) [DecidableRel G.Adj] (q : Query G) (oracle : Query G → Bool)
    (prediction : PairPrediction N) (Q : Finset (Fin N × Fin N)) (s : Machine.Store 24)
    (h6 : s 6 = RandomRAM.predictionData prediction)
    (h8 : s 8 = Machine.columnsData (Machine.directedColumns Q))
    (h13 : s 13 = Machine.Data.unary q.tail.val) (h14 : s 14 = Machine.Data.unary q.head.val)
    (h23 : s 23 = Machine.Data.unary N) (hz : s 20 = .nil ∧ s 21 = .nil ∧ s 22 = .nil)
    (h : Machine.HeapState 24) (hr : Machine.StoreRep h s) (hH : h.heap.Bounded)
    (tape : ℕ → Fin 2) (offset queries : ℕ) :
    let result := Block.wordResult G testEdgeBlock 20 21 22 h (testEdgeBudget N) oracle tape offset queries
    result.value.pc.val = testEdgeBlock.codeSize ∧ result.nextBit = offset ∧ result.queries = queries + 1 ∧
      ∃ heap out, RAM.WordRep (RAM.encodeHeap heap) result.value.state ∧ Machine.StoreRep heap out ∧
        out 8 = Machine.columnsData (Machine.directedColumns (insert (answerArc q (oracle q)) Q)) ∧
        out 7 = Machine.Data.bit (decide (oracle q ≠ prediction q.tail q.head)) ∧ out 6 = s 6 := by
  obtain ⟨out, cost, he, ho, hm, _, _, h6out, hc⟩ := testEdgeBlock_exec G q oracle prediction Q s
    h6 h8 h13 h14 h23 hz tape offset queries
  obtain ⟨hp, ht, hq, heap, hw, hro⟩ := he.compile_words (by decide) h hr hH (testEdgeBudget N) hc
  exact ⟨hp, ht, hq, heap, out, hw, hro, ho, hm, h6out⟩

end GeneralizedSorting.QueryRAM
