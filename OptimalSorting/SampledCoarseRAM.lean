import OptimalSorting.CoarseCountMachine

/-! The coarse training and split use only the public pending edge list, vertex
count, rejection allowance and the two machine devices for coins and queries. -/
namespace OptimalSorting.SampledCoarseMachine
open Model Incidences SampleCount Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open CoarseCountMachine (count)
variable {n : ℕ} {G : Graph n}

def unpackInputs : List (Op 30) := [.left 27 25,.right 0 25,.left 28 0,.right 26 0]
def initCode : Code 30 := .seq (opsCode unpackInputs) CoarseCountMachine.code
def coarseBlock : Block 30 := .seq (.base (.pure initCode)) block

def input (es : List (Edge G)) (cap : ℕ) : Data :=
  .pair (Data.unary n) (.pair (Data.unary cap) (QueryListMachine.inputList es))

def inputStore (es : List (Edge G)) (cap : ℕ) : Store 30 := fun r => if r=25 then input es cap else .nil

def inputHeap (es : List (Edge G)) (cap : ℕ) : HeapState 30 :=
  let x := pack [] (input es cap)
  ⟨x.1,fun r => if r=25 then x.2 else 0⟩

theorem input_rep (es : List (Edge G)) (cap : ℕ) : StoreRep (inputHeap es cap) (inputStore es cap) := by
  intro r; by_cases hr : r=25
  · simpa [inputHeap,inputStore,hr] using (pack_spec [] (input es cap)).2.2
  · simp only [inputHeap,inputStore,hr,if_false]; exact Represents.nil

theorem input_size (es : List (Edge G)) (cap : ℕ) : (inputHeap es cap).heap.length ≤ n+cap+es.length*(2*n+2)+2 := by
  have he := QueryListMachine.input_size es
  simp only [QueryListMachine.inputHeap,inputHeap,(pack_spec _ _).2.1,List.length_nil,Nat.zero_add,
    input,Data.nodes,Data.unary_nodes] at he ⊢
  omega

def runBudget (n m cap : ℕ) := CoarseCountMachine.budget n+budget n m (count n) cap+11

set_option maxRecDepth 10000 in
theorem coarse_exec (F : Finset (Edge G)) (h : Hidden G) (tape : ℕ → Fin 2) (cap i q : ℕ)
    (s : Store 30) (h25 : s 25 = input (edgeList F) cap) :
    let v := VectorDraw.choices (edgeList F).length tape (count n) cap i
    ∃ t c, BlockExec (Repair.graph G) (fun z => z.answer (Repair.hidden h)) tape 20 21 22 coarseBlock
      s i q t v.next (q+(if v.value.isSome then count n else 0)) c ∧ c ≤ runBudget n F.card cap ∧
      t 28 = Data.unary v.cap ∧ t 29 = Data.bit v.value.isSome ∧
      ∀ w, v.value = some w → t 18 = SplitMachine.table (array F h w) false ∧
        t 15 = SplitMachine.table (array F h w) true ∧ t 17 = SplitMachine.arcs (array F h w) ∧
        t 11 = Data.unary (array F h w).width ∧
        t 23 = Data.list ((topSort (trueArcs h (training F w)) univ n).map fun v => Data.unary v.val) := by
  let a := opsRun unpackInputs s
  have ha : Exec (opsCode unpackInputs) s a 9 := opsCode_exec ..
  have ha27 : a 27 = Data.unary n := by simp [a,unpackInputs,opsRun,Op.apply,h25,input,Data.left]
  have ha28 : a 28 = Data.unary cap := by simp [a,unpackInputs,opsRun,Op.apply,h25,input,Data.right,Data.left]
  have ha26 : a 26 = QueryListMachine.inputList (edgeList F) := by simp [a,unpackInputs,opsRun,Op.apply,h25,input,Data.right]
  obtain ⟨b,c,hb,hc,h29⟩ := CoarseCountMachine.code_exec n a ha27
  obtain ⟨out,k,ho,hk,ho28,ho29,ht⟩ := block_exec F h tape (count n) cap i q b
    ((hb.frame 27 (by decide)).trans ha27) ((hb.frame 26 (by decide)).trans ha26)
    ((hb.frame 28 (by decide)).trans ha28) h29
  exact ⟨out,_,BlockExec.seq (.base (.pure (Exec.seq ha hb) _)) ho,by unfold runBudget; omega,ho28,ho29,ht⟩

def wordResult (F : Finset (Edge G)) (h : Hidden G) (tape : ℕ → Fin 2) (cap i q : ℕ) :=
  coarseBlock.wordResult (Repair.graph G) 20 21 22 (inputHeap (edgeList F) cap) (runBudget n F.card cap)
    (fun z => z.answer (Repair.hidden h)) tape i q

theorem word_result (F : Finset (Edge G)) (h : Hidden G) (tape : ℕ → Fin 2) (cap i q : ℕ) :
    let v := VectorDraw.choices (edgeList F).length tape (count n) cap i
    let r := wordResult F h tape cap i q
    r.value.pc.val = coarseBlock.codeSize ∧ r.nextBit = v.next ∧
      r.queries = q+(if v.value.isSome then count n else 0) ∧
      r.value.state.readData (cap+count n) (r.value.state.regs 28) = Data.unary v.cap ∧
      r.value.state.readData 1 (r.value.state.regs 29) = Data.bit v.value.isSome ∧
      ∀ w, v.value = some w →
        r.value.state.readData (SplitMachine.outputSize n F.card) (r.value.state.regs 18) =
          SplitMachine.table (array F h w) false ∧
        r.value.state.readData (SplitMachine.outputSize n F.card) (r.value.state.regs 15) =
          SplitMachine.table (array F h w) true := by
  let v := VectorDraw.choices (edgeList F).length tape (count n) cap i
  obtain ⟨s,c,he,hc,h28,h29,ht⟩ := coarse_exec F h tape cap i q (inputStore (edgeList F) cap) (by simp [inputStore])
  obtain ⟨hp,hi,hq,out,hw,hr⟩ := he.compile_words (by decide) (inputHeap (edgeList F) cap)
    (input_rep (edgeList F) cap) (pack_bounded [] _ (by intro p hp; simp at hp)) (runBudget n F.card cap) hc
  have hsize (w : Tape (count n) (Fin (edgeList F).length)) (head : Bool) :
      (SplitMachine.table (array F h w) head).nodes ≤ SplitMachine.outputSize n F.card := by
    simpa only [array,predictArray,edgeList_length] using SplitMachine.table_size (array F h w) head
  have hcap : (s 28).nodes ≤ cap+count n := by rw [h28,Data.unary_nodes]; exact VectorDraw.cap_bound ..
  have hbit (b : Bool) : (Data.bit b).nodes ≤ 1 := by cases b <;> decide
  refine ⟨hp,hi,hq,(representedWord_readData out s _ hw hr 28 _ hcap).trans h28,
    (representedWord_readData out s _ hw hr 29 _ (h29 ▸ hbit _)).trans h29,?_⟩
  intro w hv
  obtain ⟨h18,h15,_⟩ := ht w hv
  exact ⟨(representedWord_readData out s _ hw hr 18 _ (h18 ▸ hsize w false)).trans h18,
    (representedWord_readData out s _ hw hr 15 _ (h15 ▸ hsize w true)).trans h15⟩

theorem weighted_budget (F : Finset (Edge G)) (cap : ℕ) :
    let b := runBudget n F.card cap
    RAM.weightedInstructionBudget (RAM.wordWidth (coarseBlock.compilationBound (inputHeap (edgeList F) cap) b)) (8*b) ≤
      8*b*(n+cap+F.card*(2*n+2)+8*b+coarseBlock.codeSize+37) := by
  dsimp only; unfold RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul_left
  have hh := Nat.log2_le_self (coarseBlock.compilationBound (inputHeap (edgeList F) cap) (runBudget n F.card cap))
  dsimp only [Block.compilationBound] at hh ⊢
  have hi := input_size (edgeList F) cap
  rw [edgeList_length] at hi
  omega

end OptimalSorting.SampledCoarseMachine
