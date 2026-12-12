import OptimalSorting.OrdinaryMachine

namespace OptimalSorting.OrdinaryMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open SampleCount PhysicalCellMachine SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

theorem flag_requests {D k : ℕ} (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (slots : ℕ → Mask.Slots G (Fin D))
    (t : ℕ) (w : ℕ → Tape k (Fin D)) (ys : List ℕ) (F : Finset ℕ) :
    (run h bits (Array.flagColumns slots t w ys F) i).queries = requests slots w ys := by
  induction ys generalizing F with
  | nil => rfl
  | cons y ys ih =>
    simp only [Array.flagColumns,Mask.tally_run,ih,requests,List.map_cons,List.sum_cons,Nat.add_comm]

def budget (n m D t k cols : ℕ) := cols*oneBudget n m D t k+3

theorem code_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (quota t : ℕ)
    {k : ℕ} (w : ℕ → Tape k (Fin a.width)) (h : Hidden G) (s : Store 35) (hin : Inputs a R t s)
    (h31 : s 31 = Data.list ((sortRows (a.columns R false)).map Data.unary))
    (h32 : s 32 = Data.list ((sortRows (a.columns R false)).map fun y => tapeData (w y)))
    (bits : ℕ → Bool) (tape : ℕ → Fin 2) (i q : ℕ) :
    let z := run h bits (a.ordinaryScreen R hr quota t w) i
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13
      code s i q out (i+z.bits) (q+z.queries) c ∧
      c ≤ budget n a.edges.length a.width t k (a.columns R false).card ∧ out 33 = liveMask a z.value := by
  let ys := sortRows (a.columns R false)
  let d := (Op.copy (33 : Fin 35) 27).apply s
  have hd : Exec (.op (.copy 33 27)) s d 1 := Exec.op _ _
  have hh : Inputs a R t d := ⟨(hd.frame 26 (by decide)).trans hin.col,(hd.frame 27 (by decide)).trans hin.mask,
    (hd.frame 28 (by decide)).trans hin.arcs,(hd.frame 29 (by decide)).trans hin.threshold,
    (hd.frame 30 (by decide)).trans hin.width⟩
  obtain ⟨out,c,ho,hc,ho33⟩ := loop_exec a R hr quota t w h ys ∅ d hh
    ((hd.frame 31 (by decide)).trans h31) ((hd.frame 32 (by decide)).trans h32)
    (by simp [d,Op.apply,retained,hin.mask]) tape i q
  have hv := Array.flagColumns_run h bits i (a.columnSlot R hr false quota) t w ys ∅
  have hq := flag_requests h bits i (a.columnSlot R hr false quota) t w ys ∅
  simp only [Array.ordinaryScreen,run_bind,Model.run,Nat.add_zero,← show ys = sortRows (a.columns R false) from rfl,
    hq,hv.1,hv.2.2]
  refine ⟨out,_,BlockExec.seq (.base (.pure hd i)) ho,?_,ho33⟩
  simp only [ys,sortRows,length_sort] at hc
  unfold budget; omega

def wordResult (h : Hidden G) (heap : HeapState 35) (m D t k cols : ℕ) (tape : ℕ → Fin 2) (i q : ℕ) :=
  code.wordResult (Repair.graph G) 0 1 13 heap (budget n m D t k cols) (fun z => z.answer (Repair.hidden h)) tape i q

theorem mask_nodes (a : Incidences.Array G) (S : Finset ℕ) : (liveMask a S).nodes ≤ 2*a.edges.length := by
  have hb (b : Bool) : (Data.bit b).nodes ≤ 1 := by cases b <;> decide
  simpa [liveMask,CellScanMachine.listData,Nat.mul_comm] using
    list_nodes_bound (List.range a.edges.length) (fun j => Data.bit (decide (j∈S))) 1 (fun j _ => hb _)

/-- With the sampled tapes in column order, the same word execution witnesses
the screen's entire remainder and its exact number of physical comparisons. -/
theorem screen_word_result (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (quota t : ℕ)
    {k : ℕ} (w : ℕ → Tape k (Fin a.width)) (h : Hidden G) (s : Store 35) (hin : Inputs a R t s)
    (h31 : s 31 = Data.list ((sortRows (a.columns R false)).map Data.unary))
    (h32 : s 32 = Data.list ((sortRows (a.columns R false)).map fun y => tapeData (w y)))
    (heap : HeapState 35) (hs : StoreRep heap s) (hh : heap.heap.Bounded)
    (bits : ℕ → Bool) (tape : ℕ → Fin 2) (i q : ℕ) :
    let actual := wordResult h heap a.edges.length a.width t k (a.columns R false).card tape i q
    let z := run h bits (a.ordinaryScreen R hr quota t w) i
    actual.value.pc.val = code.codeSize ∧ actual.nextBit = i+z.bits ∧ actual.queries = q+z.queries ∧
      actual.value.state.readData (2*a.edges.length) (actual.value.state.regs 33) = liveMask a z.value := by
  obtain ⟨b,c,hb,hc,ho⟩ := code_exec a R hr quota t w h s hin h31 h32 bits tape i q
  obtain ⟨hp,hi,hq,out,hw,hrep⟩ := hb.compile_words (by decide) heap hs hh _ hc
  exact ⟨hp,hi,hq,(representedWord_readData out b _ hw hrep 33 _ (ho ▸ mask_nodes a _)).trans ho⟩

theorem weighted_budget (n m D t k cols : ℕ) (heap : HeapState 35) :
    let b := budget n m D t k cols
    RAM.weightedInstructionBudget (RAM.wordWidth (code.compilationBound heap b)) (8*b) ≤
      8*b*(heap.heap.length+8*b+code.codeSize+39) := by
  dsimp only; unfold RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul_left
  have hh := Nat.log2_le_self (code.compilationBound heap (budget n m D t k cols))
  dsimp only [Block.compilationBound] at hh ⊢
  omega

end OptimalSorting.OrdinaryMachine
