import OptimalSorting.ReplayReportMachine

namespace OptimalSorting.ReplayReportMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine SearchProgram.Layout TraversalStepMachine
variable {n : ℕ} {G : Graph n}

def result (a : Incidences.Array G) (R I S : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota : ℕ) (h : Hidden G) :=
  let p := a.layout R hr rev quota
  CanonicalReplay.trace p h (CrossTableMachine.learned p I h) I S S.card ∅ ∅

def size (n m count : ℕ) := 1+count*(B n m+1)+count*(m*(B n m+1)+1)

theorem report_nodes (a : Incidences.Array G) (R I S : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots) (rev : Bool)
    (hS : S⊆I.image (a.code (!rev))) (quota : ℕ) (h : Hidden G) :
    (reportData S (result a R I S hr rev quota h).1).nodes ≤ size n a.edges.length I.card := by
  let p := a.layout R hr rev quota
  let z := result a R I S hr rev quota h
  let limit := B n a.edges.length
  have row_size (U : Finset ℕ) (bound : ∀ u∈U, u≤limit) : (ReplayStepMachine.rowData U).nodes ≤ U.card*(limit+1) := by
    simpa only [ReplayStepMachine.rowData,sortRows,length_sort] using list_nodes_bound (sortRows U) Data.unary limit
      (fun u hu => (Data.unary_nodes _).le.trans (bound _ ((mem_sort _).mp hu)))
  have boundS (y : ℕ) (hy : y∈S) : y≤limit := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (hS hy); exact SplitMachine.identifier_bound _ _ (mem_range.mp (hI hj))
  obtain ⟨hlen,sub⟩ := CanonicalReplay.bounded p h (CrossTableMachine.learned p I h) I S S.card ∅ ∅
  change z.1.length≤S.card at hlen
  have boundG (g : Finset ℕ) (hg : g∈z.1) : (ReplayStepMachine.rowData g).nodes ≤ a.edges.length*(limit+1) := by
    obtain ⟨y,_,hb⟩ := sub g hg
    exact (row_size g (fun u hu => UntouchedRowsMachine.row_bound a R hr rev y u (hb hu))).trans
      (Nat.mul_le_mul_right _ ((card_le_card hb).trans (UntouchedRowsMachine.row_count a R hr rev y)))
  have hcard : S.card≤I.card := (card_le_card hS).trans card_image_le
  have labels := (list_nodes_bound z.1 ReplayStepMachine.rowData _ boundG).trans
    (Nat.mul_le_mul_right _ (hlen.trans hcard))
  exact Nat.add_le_add (Nat.add_le_add_left ((row_size S boundS).trans (Nat.mul_le_mul_right _ hcard)) 1) labels

theorem budget_mono_count (n m quota j k : ℕ) (hj : j≤k) : callBudget n m j quota ≤ callBudget n m k quota := by
  unfold callBudget matrixCost prepareCost SearchOrderMachine.matrixCost SearchOrderMachine.enumCost SearchOrderMachine.buildCost
    PrecedenceMatrixMachine.columnCost CanonicalReplayMachine.budget
  gcongr

def wordResult (h : Hidden G) (heap : HeapState 48) (m count quota : ℕ) (tape : ℕ → Fin 2) (i q : ℕ) :=
  code.wordResult (Repair.graph G) 0 1 13 heap (callBudget n m count quota) (fun e => e.answer (Repair.hidden h)) tape i q

theorem replay_refinement {α : Type} (a : Incidences.Array G) (R I S : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (hS : S⊆I.image (a.code (!rev))) (quota : ℕ) (h : Hidden G) (s : Store 48) (hin : Inputs a R I S hr rev quota h s)
    (finish : List (Finset ℕ) → Model.Program G α) (bits : ℕ → Bool)
    (heap : HeapState 48) (hrep : StoreRep heap s) (hh : heap.heap.Bounded) (tape : ℕ → Fin 2) (i q : ℕ) :
    let p := a.layout R hr rev quota
    let z := result a R I S hr rev quota h
    let source := Model.run h bits (p.replay (CrossTableMachine.learned p I h) I S S.card ∅ ∅ finish) i
    let next := Model.run h bits (finish z.1) i
    let r := wordResult h heap a.edges.length I.card quota tape i q
    r.value.pc.val = code.codeSize ∧ r.nextBit = i ∧
      r.value.state.readData (size n a.edges.length I.card) (r.value.state.regs 39) = reportData S z.1 ∧
      source.value = next.value ∧ source.bits = next.bits ∧ q+source.queries = r.queries+next.queries := by
  obtain ⟨out,c,ho,hc,h39⟩ := code_exec a R I S hr hI rev hS quota h s hin tape i q
  obtain ⟨hpc,hi,he,g,hg,rep⟩ := ho.compile_words (by decide) heap hrep hh _ hc
  have hm := (representedWord_readData g out _ hg rep 39 _ (h39 ▸ report_nodes a R I S hr hI rev hS quota h)).trans h39
  dsimp only; rw [CanonicalReplay.trace_run]
  exact ⟨hpc,hi,hm,rfl,rfl,by unfold wordResult; rw [he]; exact (Nat.add_assoc ..).symm⟩

end OptimalSorting.ReplayReportMachine
