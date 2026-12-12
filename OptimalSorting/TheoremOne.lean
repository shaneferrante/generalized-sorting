import OptimalSorting.SorterExecution

/-! Theorem 1 of Behnezhad and Ferrante, *Optimal Generalized Sorting*
(December 2, 2026). One fixed bounded-word program consumes a public graph,
a legal comparison oracle and independent fair bits. Its execution includes
the integer schedules, prediction, repair, and all-edge rescue. -/
namespace OptimalSorting.SorterMachine
open Model GeneralizedSorting Machine QueryRAM Polynomial SampleCount FairCompiler
variable {n : ℕ} {G : Graph n}

/-- Public input encoding: unary graph order in register 104 and the list
of physical endpoint pairs, in input order, in register 105. -/
def inputStore (G : Graph n) : Store 106 := fun r =>
  if r=104 then Data.unary n else if r=105 then publicEdges G else .nil

def inputHeap (G : Graph n) : HeapState 106 :=
  let count := pack [] (Data.unary n)
  let graph := pack count.1 (publicEdges G)
  ⟨graph.1,fun r => if r=104 then count.2 else if r=105 then graph.2 else 0⟩

theorem input_rep (G : Graph n) : StoreRep (inputHeap G) (inputStore G) := by
  obtain ⟨_,_,cnt⟩ := pack_spec [] (Data.unary n)
  obtain ⟨pre,_,edges⟩ := pack_spec (pack [] (Data.unary n)).1 (publicEdges G)
  intro j; by_cases u : j=104
  · simpa [inputHeap,inputStore,u] using cnt.prefix pre
  · by_cases v : j=105
    · simpa [inputHeap,inputStore,v] using edges
    · simp only [inputHeap,inputStore,u,v,if_false]; exact Represents.nil

theorem bounded_input (G : Graph n) : (inputHeap G).heap.Bounded :=
  pack_bounded _ _ (pack_bounded [] _ (by intro j hj; simp at hj))

theorem input_length (G : Graph n) : (inputHeap G).heap.length≤n+n^2*(2*n+2) := by
  have h := QueryListMachine.input_size G.edges.attach
  rw [List.length_attach] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (size G)) n)

def wordRun (h : Hidden G) (fuel : ℕ) (bits : ℕ → Bool) (i : ℕ) :=
  code.wordResult (Repair.graph G) 0 1 13 (inputHeap G) fuel (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) i 0

def output {w : ℕ} (n : ℕ) (s : RAM.WordState 107 w) := s.readData (n*(n+1)) (s.regs 15)
def bitTime (G : Graph n) (fuel : ℕ) := RAM.weightedInstructionBudget (RAM.wordWidth (code.compilationBound (inputHeap G) fuel)) (8*fuel)

/-- Every physical comparison and every consumed fair bit matches the
uncached sorter, even on a tape which enters all-edge rescue. -/
theorem word_refinement : ∃ fuel time : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (h : Hidden G) (bits : ℕ → Bool) (i : ℕ),
    let z := wordRun h (fuel.eval n) bits i
    let a := Model.run h bits (rawSort G) i
    z.value.pc.val=code.codeSize ∧ output n z.value.state=vertices h.order ∧ z.nextBit=i+a.bits ∧
      z.queries=a.queries ∧ bitTime G (fuel.eval n)≤time.eval n := by
  obtain ⟨P,hP⟩ := code_exec
  refine ⟨P,8*P*(X+X^2*(2*X+2)+8*P+C (code.codeSize+110)),?_⟩
  intro n G h bits i
  obtain ⟨s,k,hs,hk,s15⟩ := hP h bits i 0 (inputStore G) ⟨by simp [inputStore],by simp [inputStore]⟩
  obtain ⟨pc,hi,hq,H,hH,rep⟩ := hs.compile_words (by decide) (inputHeap G) (input_rep G) (bounded_input G) _ hk
  have len : (s 15).nodes≤n*(n+1) := by
    rw [s15]; unfold vertices
    apply (list_nodes_bound _ _ n (fun v _ => by rw [Data.unary_nodes]; exact v.isLt.le)).trans
    rw [Repair.order_length]
  refine ⟨pc,(representedWord_readData H s _ hH rep 15 _ len).trans s15,hi,by simpa using hq,?_⟩
  simp only [eval_mul,eval_add,eval_C,eval_pow,eval_X,eval_ofNat]
  unfold bitTime RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul_left
  have hl := Nat.log2_le_self (code.compilationBound (inputHeap G) (P.eval n))
  dsimp only [Block.compilationBound] at hl ⊢
  have sz := input_length G
  omega

/-- The fixed machine sorts on every tape in polynomial bit time. For every
promised input, its actual legal comparisons have O(n log n) expectation
over independent unbiased bits. Any tape length above the stated polynomial
gives the same expected bound. The machine charges repeated comparisons. -/
theorem theorem_one : ∃ fuel time coins : Polynomial ℕ, ∀ (n : ℕ) (G : Graph n) (h : Hidden G),
    (∀ (bits : ℕ → Bool) (i : ℕ), let r := wordRun h (fuel.eval n) bits i
      r.value.pc.val=code.codeSize ∧ output n r.value.state=vertices h.order ∧
      r.nextBit-i≤coins.eval n ∧ bitTime G (fuel.eval n)≤time.eval n) ∧
    (2≤n → ∀ m≥coins.eval n,
      average (fun w : Tape m Bool => ((wordRun h (fuel.eval n) (tape w) 0).queries:ℝ)) ≤
        ((idealQueryFactor+1:ℕ)*(3/Real.log 2))*(n:ℝ)*Real.log n) := by
  obtain ⟨P,T,law⟩ := word_refinement
  obtain ⟨B,hB⟩ := DrawWork.bitLimit_polynomial
  refine ⟨P,T,B,?_⟩
  intro n G h
  have depth : bitDepth (rawSort G)≤B.eval n := (hB n) ▸ DrawWork.raw_sort_bits G
  constructor
  · intro bits i
    obtain ⟨pc,out,hi,_,ht⟩ := law h bits i
    exact ⟨pc,out,by rw [hi,Nat.add_sub_cancel_left]; exact (DrawWork.run_bits h _ bits i).trans depth,ht⟩
  · intro hn m hm
    have queries (w : Tape m Bool) := (law h (tape w) 0).2.2.2.1
    simp only [queries]
    have eq := tape_mean h (rawSort G) 1 (fun _ => 0) m (depth.trans hm)
    simp only [one_mul,add_zero] at eq
    apply eq.le.trans ((raw_sort_query_bound G h (by omega)).trans ?_)
    exact (mul_le_mul_of_nonneg_left (logarithmic_scale hn) (by positivity)).trans_eq (by ring)

end OptimalSorting.SorterMachine
