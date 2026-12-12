import OptimalSorting.SplitMachine
import GeneralizedSorting.FrozenTestWords

namespace OptimalSorting.SplitMachine
open Model Incidences GeneralizedSorting GeneralizedSorting.Machine
variable {n : ℕ} {G : Graph n}

def inputStore (a : Incidences.Array G) : Store 19 := fun r =>
  if r=17 then arcs a else if r=11 then Data.unary a.width else .nil

def inputHeap (a : Incidences.Array G) : HeapState 19 :=
  let d := pack [] (Data.unary a.width)
  let es := pack d.1 (arcs a)
  ⟨es.1, fun r => if r=17 then es.2 else if r=11 then d.2 else 0⟩

theorem heap_rep (a : Incidences.Array G) : StoreRep (inputHeap a) (inputStore a) := by
  obtain ⟨_,_,hd⟩ := pack_spec [] (Data.unary a.width)
  obtain ⟨hp,_,he⟩ := pack_spec (pack [] (Data.unary a.width)).1 (arcs a)
  intro r
  by_cases h : r=17
  · simpa [inputHeap,inputStore,h] using he
  · by_cases hw : r=11
    · simpa [inputHeap,inputStore,h,hw] using hd.prefix hp
    · simp only [inputHeap,inputStore,h,hw,if_false]; exact Represents.nil

theorem heap_bounded (a : Incidences.Array G) : (inputHeap a).heap.Bounded :=
  pack_bounded _ _ (pack_bounded [] _ (by intro p hp; simp at hp))

theorem heap_size (a : Incidences.Array G) :
    (inputHeap a).heap.length ≤ a.width+a.edges.length*(2*n+2) := by
  have hnodes (p : Arc n) (_ : p ∈ a.edges.map a.arc) : (arcData p).nodes ≤ 2*n+1 := by
    simp only [arcData,Data.nodes,Data.unary_nodes]; have := p.1.isLt; have := p.2.isLt; omega
  have he := list_nodes_bound _ _ _ hnodes
  simpa only [inputHeap,arcs,(pack_spec _ _).2.1,List.length_nil,Nat.zero_add,Data.unary_nodes,List.length_map]
    using Nat.add_le_add_left he a.width

def outputSize (n m : ℕ) := m*((n+m+1)^2+1)

theorem identifier_bound (a : Incidences.Array G) (head : Bool) {j : ℕ} (hj : j<a.edges.length) :
    a.code head j ≤ (n+a.edges.length+1)^2 := by
  have hv : a.vertex head j ≤ n := by rw [a.vertex_at hj]; split <;> exact (Fin.isLt _).le
  have hp := (DegreeSplit.pos_lt (a.vertex head) (Finset.mem_range.mpr hj)).le.trans
    (Finset.card_le_card (Finset.filter_subset _ _))
  simp only [Finset.card_range] at hp
  have hdiv := (Nat.div_le_self (DegreeSplit.position a.allSlots (a.vertex head) j) a.width).trans hp
  have hmax : max (a.vertex head j) (DegreeSplit.position a.allSlots (a.vertex head) j / a.width) ≤
      n+a.edges.length := max_le (by omega) (by omega)
  exact (Nat.pair_lt_max_add_one_sq _ _).le.trans (Nat.pow_le_pow_left (by omega) _)

theorem table_size (a : Incidences.Array G) (head : Bool) :
    (table a head).nodes ≤ outputSize n a.edges.length := by
  unfold outputSize table
  apply (list_nodes_bound _ _ ((n+a.edges.length+1)^2) _).trans
  · simp
  · intro j hj
    rw [Data.unary_nodes]
    exact identifier_bound a head (List.mem_range.mp hj)

def wordResult (a : Incidences.Array G) :=
  let b := budget n a.edges.length
  let w := RAM.wordWidth (RAM.compilationBound code (inputHeap a) b)
  RAM.wordRun (RAM.compiledWordProgram code w) (4*b) (RAM.compiledWordInitial w (inputHeap a))

/-- Both pointers in the returned word-machine state decode to the actual
row and column copy tables in the incidence array's physical edge order. -/
theorem word_result (a : Incidences.Array G) :
    let r := wordResult a
    r.pc.val = RAM.codeSize code ∧
    r.state.readData (outputSize n a.edges.length) (r.state.regs 18) = table a false ∧
    r.state.readData (outputSize n a.edges.length) (r.state.regs 15) = table a true := by
  obtain ⟨s,c,he,hc,h18,h15⟩ := code_exec a (inputStore a) (by simp [inputStore]) (by simp [inputStore])
  obtain ⟨hp,out,hw,hr⟩ := RAM.compile_budget_word_run he (inputHeap a) (heap_rep a) (heap_bounded a)
    (budget n a.edges.length) hc
  exact ⟨hp,(QueryRAM.representedWord_readData out s _ hw hr 18 _ (h18 ▸ table_size a false)).trans h18,
    (QueryRAM.representedWord_readData out s _ hw hr 15 _ (h15 ▸ table_size a true)).trans h15⟩

theorem weighted_budget (a : Incidences.Array G) :
    let b := budget n a.edges.length
    RAM.weightedInstructionBudget (RAM.wordWidth (RAM.compilationBound code (inputHeap a) b)) (4*b) ≤
      4*b*(a.width+a.edges.length*(2*n+2)+4*b+RAM.codeSize code+23) := by
  dsimp only; unfold RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul_left
  have hh := Nat.log2_le_self (RAM.compilationBound code (inputHeap a) (budget n a.edges.length))
  dsimp only [RAM.compilationBound] at hh ⊢
  have hi := heap_size a
  omega

end OptimalSorting.SplitMachine
