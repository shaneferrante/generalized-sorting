import OptimalSorting.RowScanMachine

namespace OptimalSorting.RowScanMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open SearchProgram Layout PhysicalCellMachine
variable {n : ℕ} {G : Graph n}

theorem agrees_iff (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (quota y u : ℕ) (h : Hidden G) :
    agrees h (a.physical R hr rev u y) = true ↔ u ∈ ((a.layout R hr rev quota).truth h).good y := by
  let p := a.layout R hr rev quota
  change agrees h (p.lookup u y) = true ↔ u ∈ (p.truth h).good y
  have hp := p.present u y
  cases hz : p.lookup u y with
  | none =>
    have hn : u ∉ p.neighbors y := by simpa [hz] using hp.symm
    simp [agrees,Layout.truth,Layout.view,hn]
  | some z =>
    have hu : u ∈ p.neighbors y := hp.mp (by simp [hz])
    obtain ⟨e,b⟩ := z
    simp [agrees,Layout.truth,Layout.view,hu,hz]

theorem sorted_hits (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (quota y : ℕ) (h : Hidden G) (U : Finset ℕ) :
    hits a R hr rev h y (sortRows U) = sortRows (U ∩ ((a.layout R hr rev quota).truth h).good y) := by
  let xs := hits a R hr rev h y (sortRows U)
  have hs : xs.toFinset = U ∩ ((a.layout R hr rev quota).truth h).good y := by
    ext u
    simp [xs,hits,sortRows,agrees_iff a R hr rev quota]
  have hd : xs.Nodup := (Finset.sort_nodup (· ≤ ·) U).filter _
  have hsorted : xs.Sorted (· ≤ ·) := (Finset.sort_sorted (· ≤ ·) U).filter _
  exact ((List.toFinset_sort (· ≤ ·) hd).mpr hsorted).symm.trans (congrArg sortRows hs)

theorem request_count (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (quota y : ℕ) (U : Finset ℕ) (hU : U ⊆ a.neighbors R rev y) :
    requests a R hr rev y (sortRows U) = U.card := by
  have he : requests a R hr rev y (sortRows U) = (sortRows U).length :=
    List.countP_eq_length.mpr (fun u hu => ((a.layout R hr rev quota).present u y).mpr (hU ((mem_sort _).mp hu)))
  simpa [sortRows] using he

def wordResult (h : Hidden G) (heap : HeapState 22) (m rows : ℕ) (tape : ℕ → Fin 2) (i q : ℕ) :=
  scan.wordResult (Repair.graph G) 0 1 13 heap (budget n m rows) (fun z => z.answer (Repair.hidden h)) tape i q

/-- The machine receives the sorted requested rows and the split arrays. Its
output is the canonical sorted encoding of the high-level learner's returned set. -/
theorem learn_word_result (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (quota y : ℕ) (U : Finset ℕ) (hU : U ⊆ a.neighbors R rev y)
    (h : Hidden G) (s : Store 22) (hin : Tables a R rev y s)
    (h18 : s 18 = Data.list ((sortRows U).map Data.unary)) (heap : HeapState 22) (hs : StoreRep heap s)
    (hh : heap.heap.Bounded) (bits : ℕ → Bool) (tape : ℕ → Fin 2) (i q : ℕ) :
    let actual := wordResult h heap a.edges.length U.card tape i q
    let z := Model.run h bits ((a.layout R hr rev quota).learn y U Program.done) i
    actual.value.pc.val = scan.codeSize ∧ actual.nextBit = i+z.bits ∧ actual.queries = q+z.queries ∧
      actual.value.state.readData (U.card*((n+a.edges.length+1)^2+1))
        (actual.value.state.regs 20) = Data.list ((sortRows z.value).map Data.unary) := by
  obtain ⟨b,c,hb,hc,ho⟩ := scan_exec a R hr rev h y (sortRows U) s hin h18 tape i q
  rw [sorted_hits a R hr rev quota] at ho
  rw [request_count a R hr rev quota y U hU] at hb
  simp only [sortRows,length_sort] at hc
  obtain ⟨hp,hi,hq,out,hw,hrep⟩ := hb.compile_words (by decide) heap hs hh (budget n a.edges.length U.card) hc
  rw [Layout.learn_run _ h bits i y U hU Program.done]
  simp only [Model.run,Nat.add_zero,Nat.zero_add]
  refine ⟨hp,hi,hq,(representedWord_readData out b _ hw hrep 20 _ ?_).trans ho⟩
  rw [ho]
  let S := U ∩ ((a.layout R hr rev quota).truth h).good y
  have hbnd (u : ℕ) (hu : u ∈ sortRows S) : (Data.unary u).nodes ≤ (n+a.edges.length+1)^2 := by
    have hN := hU (mem_inter.mp ((mem_sort _).mp hu)).1
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hN
    rw [Data.unary_nodes]
    exact SplitMachine.identifier_bound _ _ (mem_range.mp (hr (mem_filter.mp hj).1))
  have hlen : S.card ≤ U.card := card_le_card inter_subset_left
  have hsiz := list_nodes_bound (sortRows S) _ _ hbnd
  apply hsiz.trans
  simp only [sortRows,length_sort]
  exact Nat.mul_le_mul_right _ hlen

theorem weighted_budget (n m rows : ℕ) (heap : HeapState 22) :
    let b := budget n m rows
    RAM.weightedInstructionBudget (RAM.wordWidth (scan.compilationBound heap b)) (8*b) ≤
      8*b*(heap.heap.length+8*b+scan.codeSize+26) := by
  dsimp only; unfold RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul_left
  have hh := Nat.log2_le_self (scan.compilationBound heap (budget n m rows))
  dsimp only [Block.compilationBound] at hh ⊢
  omega

end OptimalSorting.RowScanMachine
