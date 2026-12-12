import OptimalSorting.QueryListMachine

namespace OptimalSorting.QueryListMachine
open Model Finset GeneralizedSorting Machine QueryRAM
variable {n : ℕ} {G : Graph n}

def inputList (xs : List (Edge G)) := Data.list ((xs.map device).map queryData)

def inputStore (xs : List (Edge G)) : Store 26 := fun r =>
  if r=23 then Data.unary n else if r=24 then inputList xs else .nil

def inputHeap (xs : List (Edge G)) : HeapState 26 :=
  let size := pack [] (Data.unary n)
  let edges := pack size.1 (inputList xs)
  ⟨edges.1,fun r => if r=23 then size.2 else if r=24 then edges.2 else 0⟩

theorem input_rep (xs : List (Edge G)) : StoreRep (inputHeap xs) (inputStore xs) := by
  obtain ⟨_,_,hs⟩ := pack_spec [] (Data.unary n)
  obtain ⟨hp,_,he⟩ := pack_spec (pack [] (Data.unary n)).1 (inputList xs)
  intro r
  by_cases h : r=23
  · simpa [inputHeap,inputStore,h] using hs.prefix hp
  · by_cases g : r=24
    · simpa [inputHeap,inputStore,g] using he
    · simp only [inputHeap,inputStore,h,g,if_false]; exact Represents.nil

theorem input_bounded (xs : List (Edge G)) : (inputHeap xs).heap.Bounded :=
  pack_bounded _ _ (pack_bounded [] _ (by intro p hp; simp at hp))

theorem input_size (xs : List (Edge G)) : (inputHeap xs).heap.length ≤ n+xs.length*(2*n+2) := by
  have hdata (q : Query (Repair.graph G)) (_ : q ∈ xs.map device) : (queryData q).nodes ≤ 2*n+1 := by
    simp only [queryData,Data.nodes,Data.unary_nodes]; have := q.tail.isLt; have := q.head.isLt; omega
  have ht := list_nodes_bound (xs.map device) queryData _ hdata
  simpa only [inputHeap,(pack_spec _ _).2.1,List.length_nil,Nat.zero_add,Data.unary_nodes,
    inputList,List.length_map,Nat.add_assoc] using Nat.add_le_add_left ht n

def machineRun (h : Hidden G) (xs : List (Edge G)) (bits : ℕ → Fin 2) (i q : ℕ) :=
  queryOrderBlock.wordResult (Repair.graph G) 20 21 22 (inputHeap xs) (budget n xs.length)
    (fun z => z.answer (Repair.hidden h)) bits i q

def output {w : ℕ} (n : ℕ) (s : RAM.WordState 27 w) := s.readData (n*(n+1)) (s.regs 15)

/-- The initial data consist of n and the endpoint list. No orientation matrix,
remaining mask, or topological order is supplied to the machine. -/
theorem machine_result (h : Hidden G) (xs : List (Edge G)) (bits : ℕ → Fin 2) (i q : ℕ) :
    let result := machineRun h xs bits i q
    result.value.pc.val = queryOrderBlock.codeSize ∧ result.nextBit = i ∧ result.queries = q+xs.length ∧
      output n result.value.state = Data.list ((topSort (trueArcs h xs) univ n).map (fun v => Data.unary v.val)) := by
  obtain ⟨s,c,he,hc,hs⟩ := query_order_exec h xs (inputStore xs) (by simp [inputStore])
    (by simp [inputStore,inputList]) bits i q
  obtain ⟨hp,hi,hq,hout,hw,hstore⟩ := he.compile_words (by decide) (inputHeap xs)
    (input_rep xs) (input_bounded xs) (budget n xs.length) hc
  refine ⟨hp,hi,hq,?_⟩
  have hsize : (s 15).nodes ≤ n*(n+1) := by
    rw [hs]
    apply (list_nodes_bound _ _ n (fun v _ => by rw [Data.unary_nodes]; exact v.isLt.le)).trans
    apply Nat.mul_le_mul_right
    rw [← TopologicalRAM.same_list]; exact topoListFuel_length_le .. 
  exact (representedWord_readData hout s _ hw hstore 15 _ hsize).trans hs

theorem weighted_budget (xs : List (Edge G)) :
    let b := budget n xs.length
    RAM.weightedInstructionBudget (RAM.wordWidth (queryOrderBlock.compilationBound (inputHeap xs) b)) (8*b) ≤
      8*b*(n+xs.length*(2*n+2)+8*b+queryOrderBlock.codeSize+30) := by
  dsimp only; unfold RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul_left
  have hh := Nat.log2_le_self (queryOrderBlock.compilationBound (inputHeap xs) (budget n xs.length))
  dsimp only [Block.compilationBound] at hh ⊢
  have hi := input_size xs
  omega

theorem fallback_machine (h : Hidden G) (bits : ℕ → Fin 2) (i q : ℕ) :
    let result := machineRun h G.edges.attach bits i q
    result.nextBit = i ∧ result.queries = q+G.edges.length ∧
      output n result.value.state = Data.list (h.order.map (fun v => Data.unary v.val)) := by
  obtain ⟨_,hi,hq,ho⟩ := machine_result h G.edges.attach bits i q
  have he := congrArg Run.value (fallback_exact G h (fun _ => false) 0)
  simp only [fallback,run_queryList,empty_union] at he
  rw [he] at ho
  exact ⟨hi,by simpa using hq,ho⟩

theorem coarse_machine {m : ℕ} (h : Hidden G) (F : Finset (Edge G)) (w : SampleCount.Tape m F)
    (bits : ℕ → Fin 2) (i q : ℕ) :
    let result := machineRun h (Coarse.training w) bits i q
    result.nextBit = i ∧ result.queries = q+m ∧
      output n result.value.state = Data.list (((run h (fun _ => false) (Coarse.coarse G F w) 0).value).map
        (fun v => Data.unary v.val)) := by
  obtain ⟨_,hi,hq,ho⟩ := machine_result h (Coarse.training w) bits i q
  exact ⟨hi,by simpa [Coarse.training] using hq,by simpa only [Coarse.coarse,run_queryList,empty_union] using ho⟩

end OptimalSorting.QueryListMachine
