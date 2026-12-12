import GeneralizedSorting.QueryKnowledge
import GeneralizedSorting.SubsetTestWords
import GeneralizedSorting.QueryAll
import GeneralizedSorting.MachineStraightLine

namespace GeneralizedSorting.QueryRAM

def allKnowledgeRegisters : Fin 24 → Fin 26 := Fin.castLE (by decide)
theorem allKnowledgeRegisters_injective : Function.Injective allKnowledgeRegisters := by decide

/-- Consume one public query datum; clear the query-device scratch registers. -/
def allQueryHeadCode : Machine.Code 26 := Machine.opsCode
  [.left 25 24,.left 13 25,.right 14 25,.right 24 24,.clear 20,.clear 21,.clear 22]

def allQueryBody : Block 26 := .seq (.base (.pure allQueryHeadCode))
  (knowledgeQueryBlock.rename allKnowledgeRegisters)

def allQueryBlock : Block 26 := .loop 24 allQueryBody

def allQueryBudget (N count : ℕ) : ℕ := count*(knowledgeQueryBudget N+17)+1

theorem allQueryBlock_exec {N : ℕ} (G : Input N) (qs : List (Query G))
    (oracle : Query G → Bool) (Q : Finset (Fin N × Fin N)) (s : Machine.Store 26)
    (h8 : s 8 = Machine.columnsData (Machine.directedColumns Q))
    (h24 : s 24 = Machine.Data.list (qs.map Machine.queryData))
    (tape : ℕ → Fin 2) (offset queries : ℕ) :
    ∃ out cost, BlockExec G oracle tape 20 21 22 allQueryBlock s offset queries out offset (queries+qs.length) cost ∧
      out 8 = Machine.columnsData (Machine.directedColumns (queryAllOutcome oracle qs Q)) ∧
      out 24 = .nil ∧ cost ≤ allQueryBudget N qs.length := by
  induction qs generalizing Q s queries with
  | nil => exact ⟨s,1,BlockExec.loop_nil h24,h8,h24,by simp [allQueryBudget]⟩
  | cons q rest ih =>
    let a := Machine.opsRun [.left (25 : Fin 26) 24,.left 13 25,.right 14 25,.right 24 24,.clear 20,.clear 21,.clear 22] s
    have ha : Machine.Exec allQueryHeadCode s a 15 := Machine.opsCode_exec _ _
    have ha8 := (ha.frame 8 (by decide)).trans h8
    have ha13 : a 13 = Machine.Data.unary q.tail.val := by
      simp [a,Machine.opsRun,Machine.Op.apply,h24,Machine.Data.list,Machine.queryData,Machine.Data.left,Machine.Data.right]
    have ha14 : a 14 = Machine.Data.unary q.head.val := by
      simp [a,Machine.opsRun,Machine.Op.apply,h24,Machine.Data.list,Machine.queryData,Machine.Data.left,Machine.Data.right]
    have ha24 : a 24 = Machine.Data.list (rest.map Machine.queryData) := by
      simp [a,Machine.opsRun,Machine.Op.apply,h24,Machine.Data.list,Machine.Data.right]
    have haz : a 20 = .nil ∧ a 21 = .nil ∧ a 22 = .nil := by
      simp [a,Machine.opsRun,Machine.Op.apply]
    obtain ⟨small,cb,hb,hb8,_,_,_,hcb⟩ := knowledgeQueryBlock_exec G q oracle Q
      (a ∘ allKnowledgeRegisters) ha8 ha13 ha14 haz tape offset queries
    obtain ⟨b,he,hp⟩ := hb.rename allKnowledgeRegisters allKnowledgeRegisters_injective a rfl
    have hb8' : b 8 = Machine.columnsData (Machine.directedColumns (insert (answerArc q (oracle q)) Q)) :=
      (congrFun hp 8).trans hb8
    have hb24 : b 24 = Machine.Data.list (rest.map Machine.queryData) :=
      (he.frame 24 (by decide)).trans ha24
    obtain ⟨out,cc,hc,ho8,ho24,hcc⟩ := ih _ b hb8' hb24 (queries+1)
    refine ⟨out,cb+cc+17,?_,ho8,ho24,?_⟩
    · have hh := BlockExec.loop_pair (r := (24 : Fin 26))
        (show s 24 = .pair (Machine.queryData q) (Machine.Data.list (rest.map Machine.queryData)) by simpa [Machine.Data.list] using h24)
        (BlockExec.seq (BlockExec.base (RandomRAM.BlockExec.pure ha offset)) he) hc
      convert hh using 1 <;> simp [List.length_cons] <;> omega
    · simp only [allQueryBudget,List.length_cons] at *
      nlinarith

def allQueryWordRun {N : ℕ} (G : Input N) [DecidableRel G.Adj] (count : ℕ)
    (heap : Machine.HeapState 26) (oracle : Query G → Bool) (tape : ℕ → Fin 2) (offset queries : ℕ) :=
  allQueryBlock.wordResult G 20 21 22 heap (allQueryBudget N count) oracle tape offset queries

theorem allQueryWord_correct {N : ℕ} (G : Input N) [DecidableRel G.Adj] (qs : List (Query G))
    (oracle : Query G → Bool) (Q : Finset (Fin N × Fin N)) (s : Machine.Store 26)
    (h8 : s 8 = Machine.columnsData (Machine.directedColumns Q))
    (h24 : s 24 = Machine.Data.list (qs.map Machine.queryData))
    (heap : Machine.HeapState 26) (hr : Machine.StoreRep heap s) (hH : heap.heap.Bounded)
    (tape : ℕ → Fin 2) (offset queries : ℕ) :
    let final := allQueryWordRun G qs.length heap oracle tape offset queries
    final.value.pc.val = allQueryBlock.codeSize ∧ final.nextBit = offset ∧ final.queries = queries+qs.length ∧
      ∃ hout out, RAM.WordRep (RAM.encodeHeap hout) final.value.state ∧ Machine.StoreRep hout out ∧
        out 8 = Machine.columnsData (Machine.directedColumns (queryAllOutcome oracle qs Q)) ∧ out 24 = .nil := by
  obtain ⟨out,cost,he,ho8,ho24,hc⟩ := allQueryBlock_exec G qs oracle Q s h8 h24 tape offset queries
  obtain ⟨hp,ht,hq,hout,hw,hro⟩ := he.compile_words (by decide) heap hr hH (allQueryBudget N qs.length) hc
  exact ⟨hp,ht,hq,hout,out,hw,hro,ho8,ho24⟩

def allQueryWordObserve {w : ℕ} (N : ℕ) (state : RAM.WordState 27 w) : Machine.Data :=
  state.readData (N*(2*N+1)) (state.regs 8)

theorem allQueryWord_observe {N : ℕ} (G : Input N) [DecidableRel G.Adj] (qs : List (Query G))
    (oracle : Query G → Bool) (Q : Finset (Fin N × Fin N)) (s : Machine.Store 26)
    (h8 : s 8 = Machine.columnsData (Machine.directedColumns Q))
    (h24 : s 24 = Machine.Data.list (qs.map Machine.queryData))
    (heap : Machine.HeapState 26) (hr : Machine.StoreRep heap s) (hH : heap.heap.Bounded)
    (tape : ℕ → Fin 2) (offset queries : ℕ) :
    allQueryWordObserve N (allQueryWordRun G qs.length heap oracle tape offset queries).value.state =
      Machine.columnsData (Machine.directedColumns (queryAllOutcome oracle qs Q)) := by
  obtain ⟨_,_,_,hout,out,hw,hro,ho8,_⟩ := allQueryWord_correct G qs oracle Q s h8 h24 heap hr hH tape offset queries
  have hn : (out 8).nodes ≤ N*(2*N+1) := by
    rw [ho8]
    have hh := Machine.columnsData_nodes (Machine.directedColumns (queryAllOutcome oracle qs Q)) N (by
      intro col hcol
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hcol
      simp [Machine.columnBits_length])
    simpa only [Machine.directedColumns_length] using hh
  exact (representedWord_readData hout out _ hw hro 8 _ hn).trans ho8


theorem allQueryWord_law {N : ℕ} (G : Input N) [DecidableRel G.Adj] (qs : List (Query G))
    (oracle : Query G → Bool) (Q : Finset (Fin N × Fin N)) (s : Machine.Store 26)
    (h8 : s 8 = Machine.columnsData (Machine.directedColumns Q))
    (h24 : s 24 = Machine.Data.list (qs.map Machine.queryData))
    (heap : Machine.HeapState 26) (hr : Machine.StoreRep heap s) (hH : heap.heap.Bounded) :
    (fairBits 0).map (fun digits =>
      allQueryWordObserve N (allQueryWordRun G qs.length heap oracle (tapeOfDigits digits) 0 0).value.state) =
      ((queryAll qs Q).law oracle).map (fun known => Machine.columnsData (Machine.directedColumns known)) := by
  simp only [allQueryWord_observe G qs oracle Q s h8 h24 heap hr hH,queryAll_law,PMF.pure_map]
  exact PMF.map_const _ _

theorem allQueryWord_weighted_bound (N count : ℕ) (heap : Machine.HeapState 26) :
    RAM.weightedInstructionBudget (RAM.wordWidth (allQueryBlock.compilationBound heap (allQueryBudget N count)))
      (8*allQueryBudget N count) ≤
    8*allQueryBudget N count*(heap.heap.length+8*allQueryBudget N count+allQueryBlock.codeSize+30) := by
  have hl := Nat.log2_le_self (allQueryBlock.compilationBound heap (allQueryBudget N count))
  unfold RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul_left
  dsimp [Block.compilationBound] at hl ⊢
  omega

end GeneralizedSorting.QueryRAM
