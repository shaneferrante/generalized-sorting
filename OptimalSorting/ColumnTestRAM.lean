import OptimalSorting.ColumnTestMachine

namespace OptimalSorting.ColumnTestMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open SampleCount Mask CrossCost
variable {n : ℕ} {G : Graph n}

def wordResult (h : Hidden G) (heap : HeapState 26) (m D t k A B : ℕ) (tape : ℕ → Fin 2) (i q : ℕ) :=
  (code A B).wordResult (Repair.graph G) 0 1 13 heap (budget n m D t k A B)
    (fun z => z.answer (Repair.hidden h)) tape i q

theorem word_result (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (quota y t A B : ℕ) {k : ℕ} (w : Tape k (Fin a.width)) (h : Hidden G) (s : Store 26)
    (hin : Inputs a R rev y t (List.ofFn w) s) (heap : HeapState 26) (hs : StoreRep heap s)
    (hh : heap.heap.Bounded) (tape : ℕ → Fin 2) (i q : ℕ) :
    let actual := wordResult h heap a.edges.length a.width t k A B tape i q
    let slots := a.columnSlot R hr rev quota y
    actual.value.pc.val = (code A B).codeSize ∧ actual.nextBit = i ∧
      actual.queries = q+(List.ofFn w).countP (fun z => (slots z).isSome) ∧
      actual.value.state.readData 1 (actual.value.state.regs 2) =
        Data.bit (decide (A*t*k ≤ B*a.width*hits (badSet h slots) w)) := by
  obtain ⟨b,c,he,hc,h2⟩ := code_exec a R hr rev quota y t A B (List.ofFn w) h s hin tape i q
  simp only [List.length_ofFn,count_hits] at hc h2
  obtain ⟨hp,hi,hq,out,hw,hrep⟩ := he.compile_words (by decide) heap hs hh _ hc
  refine ⟨hp,hi,hq,(representedWord_readData out b _ hw hrep 2 1 ?_).trans h2⟩
  have hb (bit : Bool) : (Data.bit bit).nodes ≤ 1 := by cases bit <;> decide
  rw [h2]; exact hb _

theorem mask_word_result (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (quota y t : ℕ) {k : ℕ} (w : Tape k (Fin a.width)) (h : Hidden G) (s : Store 26)
    (hin : Inputs a R rev y t (List.ofFn w) s) (heap : HeapState 26) (hs : StoreRep heap s)
    (hh : heap.heap.Bounded) (bits : ℕ → Bool) (tape : ℕ → Fin 2) (i q : ℕ) :
    let actual := wordResult h heap a.edges.length a.width t k 3 4 tape i q
    let z := run h bits (positive (a.columnSlot R hr rev quota y) t w) i
    actual.value.pc.val = (code 3 4).codeSize ∧ actual.nextBit = i+z.bits ∧ actual.queries = q+z.queries ∧
      actual.value.state.readData 1 (actual.value.state.regs 2) = Data.bit z.value := by
  simpa only [positive_run,Nat.add_zero] using word_result a R hr rev quota y t 3 4 w h s hin heap hs hh tape i q

theorem weighted_budget (n m D t k A B : ℕ) (heap : HeapState 26) :
    let b := budget n m D t k A B
    RAM.weightedInstructionBudget (RAM.wordWidth ((code A B).compilationBound heap b)) (8*b) ≤
      8*b*(heap.heap.length+8*b+(code A B).codeSize+30) := by
  dsimp only; unfold RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul_left
  have hh := Nat.log2_le_self ((code A B).compilationBound heap (budget n m D t k A B))
  dsimp only [Block.compilationBound] at hh ⊢
  omega

end OptimalSorting.ColumnTestMachine
