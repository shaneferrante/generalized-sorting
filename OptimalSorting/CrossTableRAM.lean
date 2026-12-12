import OptimalSorting.CrossTableMachine

namespace OptimalSorting.CrossTableMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

def tableSize (n m count : ℕ) :=
  let B := (n+m+1)^2+1
  count*B+count*(count*B+1)+1

theorem table_nodes (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (quota : ℕ) (h : Hidden G) : (crossTable a R I hr rev quota h).nodes ≤ tableSize n a.edges.length I.card := by
  let U := I.image (a.code rev)
  let Y := I.image (a.code (!rev))
  let B := (n+a.edges.length+1)^2
  have bound (side : Bool) (x : ℕ) (hx : x∈I.image (a.code side)) : (Data.unary x).nodes ≤ B := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    rw [Data.unary_nodes]
    exact SplitMachine.identifier_bound a side (mem_range.mp (hI hj))
  have cols := list_nodes_bound (sortRows Y) Data.unary B (fun y hy => bound (!rev) y ((mem_sort _).mp hy))
  have rowSize (y : ℕ) : (goodRows a R U hr rev quota h y).nodes ≤ I.card*(B+1) := by
    let S := U ∩ ((a.layout R hr rev quota).truth h).good y
    have hs := list_nodes_bound (sortRows S) Data.unary B (fun u hu => bound rev u (mem_inter.mp ((mem_sort _).mp hu)).1)
    apply hs.trans
    simp only [sortRows,length_sort]
    exact Nat.mul_le_mul_right _ ((card_le_card (inter_subset_left (s₁ := U))).trans card_image_le)
  have rows := list_nodes_bound (sortRows Y) (goodRows a R U hr rev quota h) (I.card*(B+1)) (fun y _ => rowSize y)
  change 1+_+_ ≤ _
  apply (Nat.add_le_add (Nat.add_le_add_left cols 1) rows).trans
  simp only [sortRows,length_sort]
  unfold tableSize
  have hy : Y.card ≤ I.card := card_image_le
  rw [Nat.add_comm 1 _,Nat.add_right_comm _ 1 _]; dsimp only [B] at *; gcongr

def learned (p : SearchProgram.Layout G) (I : Finset ℕ) (h : Hidden G) (y : ℕ) : Finset ℕ :=
  if y∈sortRows (I.image p.col) then I.image p.row ∩ (p.truth h).good y else ∅

def wordResult (h : Hidden G) (heap : HeapState 34) (m count : ℕ) (tape : ℕ → Fin 2) (i q : ℕ) :=
  code.wordResult (Repair.graph G) 0 1 13 heap (budget n m count) (fun z => z.answer (Repair.hidden h)) tape i q

/-- The table contains precisely the known rows used to build the precedence
relation. Every occupied cross edge is charged once. -/
theorem cross_refinement {α : Type} (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (quota : ℕ) (h : Hidden G) (s : Store 34) (hin : Inputs a R I rev s)
    (heap : HeapState 34) (hs : StoreRep heap s) (hh : heap.heap.Bounded)
    (finish : (ℕ → Finset ℕ) → Model.Program G α) (bits : ℕ → Bool) (tape : ℕ → Fin 2) (i q : ℕ) :
    let p := a.layout R hr rev quota
    let U := I.image p.row
    let ys := sortRows (I.image p.col)
    let known := fun y => if y∈ys then U ∩ (p.truth h).good y else ∅
    let actual := wordResult h heap a.edges.length I.card tape i q
    let z := Model.run h bits (p.cross U finish ys (fun _ => ∅)) i
    let next := Model.run h bits (finish known) i
    actual.value.pc.val = code.codeSize ∧ actual.nextBit = i ∧
      actual.value.state.readData (tableSize n a.edges.length I.card) (actual.value.state.regs 32) = crossTable a R I hr rev quota h ∧
      z.value = next.value ∧ z.bits = next.bits ∧ q+z.queries = actual.queries+next.queries := by
  obtain ⟨out,c,ho,hc,h32⟩ := code_exec a R I hr hI rev quota h s hin tape i q
  obtain ⟨hpc,hi,hq,g,hg,hrep⟩ := ho.compile_words (by decide) heap hs hh _ hc
  have mem := (representedWord_readData g out _ hg hrep 32 _ (h32 ▸ table_nodes a R I hr hI rev quota h)).trans h32
  dsimp only; rw [cross_run]
  exact ⟨hpc,hi,mem,rfl,rfl,by unfold wordResult; rw [hq]; dsimp only; omega⟩

end OptimalSorting.CrossTableMachine
