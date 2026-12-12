import GeneralizedSorting.MachineSignedKnowledge
import GeneralizedSorting.QueryCompiledRun

namespace GeneralizedSorting.QueryRAM

/-- Query endpoints13/14, encode the answer in18 and update the knowledge
matrix8 using that answer. Scratch20/21/22 must initially be nil. -/
def knowledgeQueryBlock : Block 24 := .seq (.ask 13 14 18) (.base (.pure Machine.signedKnowledgeCode))

def knowledgeQueryBudget (N : ℕ) : ℕ := 34 * N + 63

theorem knowledgeQueryBlock_exec {N : ℕ} (G : Input N) (q : Query G) (oracle : Query G → Bool)
    (Q : Finset (Fin N × Fin N)) (s : Machine.Store 24)
    (h8 : s 8 = Machine.columnsData (Machine.directedColumns Q))
    (h13 : s 13 = Machine.Data.unary q.tail.val) (h14 : s 14 = Machine.Data.unary q.head.val)
    (hz : s 20 = .nil ∧ s 21 = .nil ∧ s 22 = .nil) (tape : ℕ → Fin 2) (offset queries : ℕ) :
    ∃ out cost, BlockExec G oracle tape 20 21 22 knowledgeQueryBlock s offset queries out offset (queries + 1) cost ∧
      out 8 = Machine.columnsData (Machine.directedColumns (insert (answerArc q (oracle q)) Q)) ∧
      out 13 = s 13 ∧ out 14 = s 14 ∧ out 18 = Machine.Data.bit (oracle q) ∧ cost ≤ knowledgeQueryBudget N := by
  let mid := Function.update s (18 : Fin 24) (Machine.Data.bit (oracle q))
  have hq := BlockExec.ask (oracle := oracle) (tape := tape) (c := (20 : Fin 24)) (x := 21) (y := 22)
    q (13 : Fin 24) 14 18 s offset queries h13 h14 hz (by decide) (by decide)
  obtain ⟨out, he, ho, hu, hv⟩ := Machine.signedKnowledgeCode_exec q (oracle q) Q mid
    (by simpa [mid] using h8) (by simpa [mid] using h13) (by simpa [mid] using h14) (by simp [mid])
  refine ⟨out, 1 + (q.tail.val + q.head.val + 2) + Machine.signedKnowledgeCost q.tail.val q.head.val (oracle q),
    BlockExec.seq hq (BlockExec.base (RandomRAM.BlockExec.pure he _)), ho, ?_, ?_, ?_, ?_⟩
  · simpa [mid] using hu
  · simpa [mid] using hv
  · exact (he.frame 18 (by decide)).trans (by simp [mid])
  · have hb := Machine.signedKnowledgeCost_bound q.tail q.head (oracle q)
    dsimp only [knowledgeQueryBudget]
    omega

theorem knowledgeQuery_words {N : ℕ} (G : Input N) [DecidableRel G.Adj] (q : Query G) (oracle : Query G → Bool)
    (Q : Finset (Fin N × Fin N)) (s : Machine.Store 24)
    (h8 : s 8 = Machine.columnsData (Machine.directedColumns Q))
    (h13 : s 13 = Machine.Data.unary q.tail.val) (h14 : s 14 = Machine.Data.unary q.head.val)
    (hz : s 20 = .nil ∧ s 21 = .nil ∧ s 22 = .nil)
    (h : Machine.HeapState 24) (hr : Machine.StoreRep h s) (hH : h.heap.Bounded)
    (tape : ℕ → Fin 2) (offset queries : ℕ) :
    let result := Block.wordResult G knowledgeQueryBlock 20 21 22 h (knowledgeQueryBudget N) oracle tape offset queries
    result.value.pc.val = knowledgeQueryBlock.codeSize ∧ result.nextBit = offset ∧ result.queries = queries + 1 ∧
      ∃ heap out, RAM.WordRep (RAM.encodeHeap heap) result.value.state ∧ Machine.StoreRep heap out ∧
        out 8 = Machine.columnsData (Machine.directedColumns (insert (answerArc q (oracle q)) Q)) ∧
        out 13 = s 13 ∧ out 14 = s 14 ∧ out 18 = Machine.Data.bit (oracle q) := by
  obtain ⟨out, cost, he, ho, hu, hv, hb, hc⟩ := knowledgeQueryBlock_exec G q oracle Q s h8 h13 h14 hz tape offset queries
  obtain ⟨hp, ht, hq, heap, hw, hro⟩ := he.compile_words (by decide) h hr hH (knowledgeQueryBudget N) hc
  exact ⟨hp, ht, hq, heap, out, hw, hro, ho, hu, hv, hb⟩

end GeneralizedSorting.QueryRAM
