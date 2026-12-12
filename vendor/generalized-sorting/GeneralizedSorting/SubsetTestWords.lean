import GeneralizedSorting.QuerySubsetTest
import GeneralizedSorting.FrozenTestWords

namespace GeneralizedSorting.QueryRAM

def SubsetInput {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : PairPrediction N) (Q : Finset (Fin N × Fin N)) (S : Finset (Fin m))
    (R confidence : ℕ) (s : Machine.Store 60) : Prop :=
  s 20 = Machine.Data.unary R ∧ s 21 = Machine.Data.unary confidence ∧
  s 32 = RandomRAM.predictionData prediction ∧ s 34 = Machine.columnsData (Machine.directedColumns Q) ∧
  s 49 = Machine.Data.unary N ∧ s 58 = Machine.queryTableData edgeAt ∧ s 59 = Machine.subsetMaskData S

def subsetWordRun {N : ℕ} (G : Input N) [DecidableRel G.Adj] (m R confidence : ℕ)
    (h : Machine.HeapState 60) (oracle : Query G → Bool) (tape : ℕ → Fin 2) (offset queries : ℕ) :=
  subsetBlock.wordResult G 46 47 48 h (subsetBudget N m R confidence) oracle tape offset queries

theorem subsetWord_correct {N m : ℕ} (G : Input N) [DecidableRel G.Adj] (edgeAt : Fin m → Query G)
    (oracle : Query G → Bool) (prediction : PairPrediction N) (Q : Finset (Fin N × Fin N))
    (S : Finset (Fin m)) (R confidence : ℕ) (s : Machine.Store 60)
    (hi : SubsetInput edgeAt prediction Q S R confidence s)
    (h : Machine.HeapState 60) (hr : Machine.StoreRep h s) (hH : h.heap.Bounded)
    (tape : ℕ → Fin 2) (offset queries : ℕ) :
    let result := ((subsetSpec edgeAt prediction oracle Q S R confidence).run tape offset).1
    let final := subsetWordRun G m R confidence h oracle tape offset queries
    final.value.pc.val = subsetBlock.codeSize ∧ final.nextBit = offset + subsetCoins S R confidence ∧
      final.queries = queries + subsetQueries edgeAt prediction oracle S R confidence tape offset ∧
      final.queries ≤ queries + Machine.testSampleCount R confidence ∧
      ∃ heap out, RAM.WordRep (RAM.encodeHeap heap) final.value.state ∧ Machine.StoreRep heap out ∧
        out 34 = Machine.columnsData (Machine.directedColumns result.1) ∧ out 33 = Machine.Data.bit result.2 := by
  obtain ⟨out, cost, he, ho34, ho33, hc⟩ := subsetBlock_exec G edgeAt oracle prediction Q S R confidence s
    hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2.1 hi.2.2.2.2.2.2 tape offset queries
  obtain ⟨hp, ht, hq, heap, hw, hro⟩ := he.compile_words (by decide) h hr hH (subsetBudget N m R confidence) hc
  refine ⟨hp, ht, hq, ?_, heap, out, hw, hro, ho34, ho33⟩
  dsimp only [subsetWordRun]
  rw [hq]
  exact Nat.add_le_add_left (subsetQueries_le edgeAt prediction oracle S R confidence tape offset) queries

def testSummaryData {N : ℕ} (result : TestSummary N) : Machine.Data :=
  .pair (Machine.columnsData (Machine.directedColumns result.1)) (Machine.Data.bit result.2)

/-- Bounded observation only; external serialization remains separate. -/
def subsetWordObserve {w : ℕ} (N : ℕ) (state : RAM.WordState 61 w) : Machine.Data :=
  .pair (state.readData (N * (2 * N + 1)) (state.regs 34)) (state.readData 1 (state.regs 33))

def subsetWordClean {w : ℕ} (state : RAM.WordState 61 w) : Bool := decide (state.readData 1 (state.regs 33) = .nil)

theorem subsetWord_observe {N m : ℕ} (G : Input N) [DecidableRel G.Adj] (edgeAt : Fin m → Query G)
    (oracle : Query G → Bool) (prediction : PairPrediction N) (Q : Finset (Fin N × Fin N))
    (S : Finset (Fin m)) (R confidence : ℕ) (s : Machine.Store 60)
    (hi : SubsetInput edgeAt prediction Q S R confidence s)
    (h : Machine.HeapState 60) (hr : Machine.StoreRep h s) (hH : h.heap.Bounded)
    (tape : ℕ → Fin 2) (offset queries : ℕ) :
    let result := ((subsetSpec edgeAt prediction oracle Q S R confidence).run tape offset).1
    let final := subsetWordRun G m R confidence h oracle tape offset queries
    subsetWordObserve N final.value.state = testSummaryData result ∧
      subsetWordClean final.value.state = !result.2 := by
  let result := ((subsetSpec edgeAt prediction oracle Q S R confidence).run tape offset).1
  let final := subsetWordRun G m R confidence h oracle tape offset queries
  obtain ⟨_, _, _, _, heap, out, hw, hro, ho34, ho33⟩ :=
    subsetWord_correct G edgeAt oracle prediction Q S R confidence s hi h hr hH tape offset queries
  have hn34 : (out 34).nodes ≤ N * (2 * N + 1) := by
    rw [ho34]
    have hh := Machine.columnsData_nodes (Machine.directedColumns result.1) N (by
      intro col hcol
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hcol
      simp [Machine.columnBits_length])
    simpa only [Machine.directedColumns_length] using hh
  have hn33 : (out 33).nodes ≤ 1 := by rw [ho33]; cases result.2 <;> simp [Machine.Data.bit, Machine.Data.nodes]
  have hv34 : final.value.state.readData (N * (2 * N + 1)) (final.value.state.regs 34) =
      Machine.columnsData (Machine.directedColumns result.1) :=
    (representedWord_readData heap out _ hw hro 34 _ hn34).trans ho34
  have hv33 : final.value.state.readData 1 (final.value.state.regs 33) = Machine.Data.bit result.2 :=
    (representedWord_readData heap out _ hw hro 33 _ hn33).trans ho33
  change subsetWordObserve N final.value.state = testSummaryData result ∧ subsetWordClean final.value.state = !result.2
  constructor
  · simp only [subsetWordObserve, testSummaryData, hv34, hv33]
  · simp only [subsetWordClean, hv33]
    cases result.2 <;> rfl

theorem subsetWord_weighted_bound (N m R confidence : ℕ) (h : Machine.HeapState 60) :
    RAM.weightedInstructionBudget (RAM.wordWidth (subsetBlock.compilationBound h (subsetBudget N m R confidence)))
      (8 * subsetBudget N m R confidence) ≤
    8 * subsetBudget N m R confidence *
      (h.heap.length + 8 * subsetBudget N m R confidence + subsetBlock.codeSize + 64) := by
  have hl := Nat.log2_le_self (subsetBlock.compilationBound h (subsetBudget N m R confidence))
  unfold RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul_left
  dsimp [Block.compilationBound] at hl ⊢
  omega

end GeneralizedSorting.QueryRAM
