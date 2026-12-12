import OptimalSorting.CoarseSplitMachine

namespace OptimalSorting.CoarseSplitMachine
open Model Finset Incidences GeneralizedSorting GeneralizedSorting.Machine QueryRAM
variable {n : ℕ} {G : Graph n}

def inputStore (es train : List (Edge G)) : Store 28 := fun r =>
  if r=27 then Data.unary n else if r=26 then QueryListMachine.inputList es
    else if r=24 then QueryListMachine.inputList train else .nil

def inputHeap (es train : List (Edge G)) : HeapState 28 :=
  let v := pack [] (Data.unary n)
  let p := pack v.1 (QueryListMachine.inputList es)
  let t := pack p.1 (QueryListMachine.inputList train)
  ⟨t.1, fun r => if r=27 then v.2 else if r=26 then p.2 else if r=24 then t.2 else 0⟩

theorem heap_rep (es train : List (Edge G)) : StoreRep (inputHeap es train) (inputStore es train) := by
  let v := pack [] (Data.unary n)
  let p := pack v.1 (QueryListMachine.inputList es)
  obtain ⟨_,_,hn⟩ := pack_spec [] (Data.unary n)
  obtain ⟨hp,_,he⟩ := pack_spec v.1 (QueryListMachine.inputList es)
  obtain ⟨ht,_,hd⟩ := pack_spec p.1 (QueryListMachine.inputList train)
  intro r
  by_cases h : r=27
  · simpa [inputHeap,inputStore,h,v,p] using (hn.prefix hp).prefix ht
  · by_cases g : r=26
    · simpa [inputHeap,inputStore,h,g,v,p] using he.prefix ht
    · by_cases j : r=24
      · simpa [inputHeap,inputStore,h,g,j,v,p] using hd
      · simp only [inputHeap,inputStore,h,g,j,if_false]; exact Represents.nil

theorem heap_bounded (es train : List (Edge G)) : (inputHeap es train).heap.Bounded :=
  pack_bounded _ _ (pack_bounded _ _ (pack_bounded [] _ (by intro p hp; simp at hp)))

theorem heap_size (es train : List (Edge G)) :
    (inputHeap es train).heap.length ≤ n+(es.length+train.length)*(2*n+2) := by
  have h (ls : List (Edge G)) := QueryListMachine.input_size ls
  simp only [QueryListMachine.inputHeap,inputHeap,(pack_spec _ _).2.1,List.length_nil,Nat.zero_add,
    Data.unary_nodes] at h ⊢
  rw [Nat.add_mul]
  have he := h es
  have ht := h train
  omega

def wordResult (F : Finset (Edge G)) (train : List (Edge G)) (h : Hidden G) (tape : ℕ → Fin 2) (i q : ℕ) :=
  block.wordResult (Repair.graph G) 20 21 22 (inputHeap (edgeList F) train)
    (budget n F.card train.length) (fun z => z.answer (Repair.hidden h)) tape i q

theorem word_result (F : Finset (Edge G)) (train : List (Edge G)) (h : Hidden G) (tape : ℕ → Fin 2) (i q : ℕ) :
    let r := wordResult F train h tape i q
    let xs := topSort (trueArcs h train) univ n
    let a := predictArray F (orderPredict xs) (F.card ⌈/⌉ n)
    r.value.pc.val = block.codeSize ∧ r.nextBit = i ∧ r.queries = q+train.length ∧
      r.value.state.readData (SplitMachine.outputSize n F.card) (r.value.state.regs 18) = SplitMachine.table a false ∧
      r.value.state.readData (SplitMachine.outputSize n F.card) (r.value.state.regs 15) = SplitMachine.table a true := by
  let es := edgeList F
  let xs := topSort (trueArcs h train) univ n
  let a := predictArray F (orderPredict xs) (F.card ⌈/⌉ n)
  obtain ⟨s,c,he,hc,h18,h15,_⟩ := exec F train h (inputStore es train)
    (by simp [inputStore])
    (by change QueryListMachine.inputList es = Data.list (es.map OrderArcMachine.edgeData)
        rw [QueryListMachine.inputList,List.map_map]; rfl)
    (by simp [inputStore]) tape i q
  obtain ⟨hp,hi,hq,out,hw,hr⟩ := he.compile_words (by decide) (inputHeap es train) (heap_rep es train)
    (heap_bounded es train) (budget n F.card train.length) hc
  have size (head : Bool) : (SplitMachine.table a head).nodes ≤ SplitMachine.outputSize n F.card := by
    simpa only [a,predictArray,edgeList_length] using SplitMachine.table_size a head
  exact ⟨hp,hi,hq,(representedWord_readData out s _ hw hr 18 _ (h18 ▸ size false)).trans h18,
    (representedWord_readData out s _ hw hr 15 _ (h15 ▸ size true)).trans h15⟩

/-- The training tape may contain repeats. Each entry is queried once and each
incidence table matches the predictor on that very tape. -/
theorem coarse_tables {k : ℕ} (F : Finset (Edge G)) (w : SampleCount.Tape k F)
    (h : Hidden G) (bits : ℕ → Bool) (tape : ℕ → Fin 2) (i q : ℕ) :
    let r := wordResult F (Coarse.training w) h tape i q
    let a := predictArray F (orderPredict (run h bits (Coarse.coarse G F w) i).value) (F.card ⌈/⌉ n)
    r.nextBit = i ∧ r.queries = q+k ∧
      r.value.state.readData (SplitMachine.outputSize n F.card) (r.value.state.regs 18) = SplitMachine.table a false ∧
      r.value.state.readData (SplitMachine.outputSize n F.card) (r.value.state.regs 15) = SplitMachine.table a true := by
  obtain ⟨_,hi,hq,h18,h15⟩ := word_result F (Coarse.training w) h tape i q
  exact ⟨hi,by simpa [Coarse.training] using hq,by simpa [Coarse.coarse,run_queryList] using h18,
    by simpa [Coarse.coarse,run_queryList] using h15⟩

theorem weighted_budget (F : Finset (Edge G)) (train : List (Edge G)) :
    let b := budget n F.card train.length
    RAM.weightedInstructionBudget (RAM.wordWidth (block.compilationBound (inputHeap (edgeList F) train) b)) (8*b) ≤
      8*b*(n+(F.card+train.length)*(2*n+2)+8*b+block.codeSize+32) := by
  dsimp only; unfold RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul_left
  have hh := Nat.log2_le_self (block.compilationBound (inputHeap (edgeList F) train) (budget n F.card train.length))
  dsimp only [Block.compilationBound] at hh ⊢
  have hi := heap_size (edgeList F) train
  rw [edgeList_length] at hi
  omega

end OptimalSorting.CoarseSplitMachine
