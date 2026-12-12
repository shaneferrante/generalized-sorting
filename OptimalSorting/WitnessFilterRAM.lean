import OptimalSorting.WitnessFilterMachine
import OptimalSorting.PairSamplingRAM

namespace OptimalSorting.WitnessFilterMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open SampleCount PhysicalCellMachine SearchProgram.Layout PairParameters
variable {n : ℕ} {G : Graph n}

def unpack : Code 35 := opsCode [.left 29 25,.right 32 25]
def pass : Block 35 := .seq (.base (.pure unpack)) code

structure PassInputs (a : Incidences.Array G) (A R : Finset ℕ) (rev : Bool) (t : ℕ) {k N : ℕ}
    (masks : Tape (a.columns A rev).card (Tape k (Fin a.width))) (js : Tape N (Fin (WitnessMachine.domain n a.width)))
    (s : Store 35) : Prop where
  packet : s 25 = .pair (PairDrawMachine.columnPayload a A rev masks) (WitnessMachine.indices js)
  threshold : s 26 = Data.unary t
  width : s 27 = Data.unary a.width
  cols : s 28 = SplitMachine.table a (!rev)
  mask : s 30 = liveMask a R
  arcs : s 31 = SplitMachine.arcs a

def maskFamily (a : Incidences.Array G) (A : Finset ℕ) (rev : Bool) {k : ℕ} (hd : 0<a.width)
    (w : Tape (a.columns A rev).card (Tape k (Fin a.width))) :=
  Independent.extend (a.columns A rev) (ColumnDraw.asFamily _ w) (Array.blankTape _ k hd)

def samples {D N : ℕ} (draw : Tape N (Fin D)) := List.ofFn fun x => (draw x).val

def selected (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota t : ℕ)
    (hd : 0<a.width) {k N : ℕ} (w : Tape (a.columns A rev).card (Tape k (Fin a.width)))
    (draw : Tape N (Fin (WitnessMachine.domain n a.width))) (h : Hidden G) :=
  accumulate (accepted (a.layout R hr rev quota) h R (a.columnSlot R hr rev quota) t (maskFamily a A rev hd w)) (samples draw) ∅

def passBudget (n m D t k N : ℕ) := budget n m D t k (2*n*D) N+6

theorem pass_exec (a : Incidences.Array G) (A R : Finset ℕ) (ha : A⊆a.allSlots) (hR : R⊆A) (rev : Bool)
    (quota t : ℕ) (hd : 0<a.width) {k N : ℕ} (w : Tape (a.columns A rev).card (Tape k (Fin a.width)))
    (draw : Tape N (Fin (WitnessMachine.domain n a.width))) (s : Store 35) (hin : PassInputs a A R rev t w draw s)
    (h : Hidden G) (tape : ℕ → Fin 2) (i q : ℕ) :
    let hr := hR.trans ha
    let cost := ((samples draw).map (charge (a.layout R hr rev quota) h R (a.columnSlot R hr rev quota) (maskFamily a A rev hd w))).sum
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 pass s i q out i (q+cost) c ∧
      c ≤ passBudget n a.edges.length a.width t k N ∧ out 33 = Data.list ((sortRows (selected a A R hr rev quota t hd w draw h)).map Data.unary) := by
  let d := opsRun [.left 29 25,.right 32 25] s
  have he : Exec unpack s d 5 := opsCode_exec ..
  let C := a.columns A rev
  let W := maskFamily a A rev hd w
  have hin' : WitnessStepMachine.Inputs a R C rev t W d := by
    refine ⟨(he.frame 26 (by decide)).trans hin.threshold,(he.frame 27 (by decide)).trans hin.width,
      (he.frame 28 (by decide)).trans hin.cols,?_,(he.frame 30 (by decide)).trans hin.mask,(he.frame 31 (by decide)).trans hin.arcs⟩
    simp only [d,opsRun,Op.apply,hin.packet,Data.left,PairDrawMachine.columnPayload]
    exact congrArg _ (SampledColumnsMachine.tapes_eq C w (Array.blankTape _ k hd))
  have h32 : d 32 = Data.list ((samples draw).map Data.unary) := by
    simp [d,opsRun,Op.apply,hin.packet,Data.right,WitnessMachine.indices,samples,List.map_ofFn,Function.comp_def]
  have bound (j : ℕ) (hj : j∈samples draw) : j≤2*n*a.width := by
    obtain ⟨x,rfl⟩ := List.mem_ofFn.mp hj
    exact (draw x).isLt.le.trans_eq (WitnessMachine.domain_eq ..)
  obtain ⟨out,c,ho,hc,h33⟩ := code_exec a R C (hR.trans ha) rev quota t W (Finset.image_subset_image hR)
    (Finset.image_subset_image ha) h _ (samples draw) bound d hin' h32 tape i q
  exact ⟨out,_,BlockExec.seq (.base (.pure he i)) ho,by simpa [passBudget,samples,Nat.add_comm] using Nat.add_le_add_right hc 6,h33⟩

def wordResult (h : Hidden G) (heap : HeapState 35) (m D t k N : ℕ) (tape : ℕ → Fin 2) (i q : ℕ) :=
  pass.wordResult (Repair.graph G) 0 1 13 heap (passBudget n m D t k N) (fun z => z.answer (Repair.hidden h)) tape i q

theorem selected_nodes (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool)
    (quota t : ℕ) (hd : 0<a.width) {k N : ℕ} (w : Tape (a.columns A rev).card (Tape k (Fin a.width)))
    (draw : Tape N (Fin (WitnessMachine.domain n a.width))) (h : Hidden G) :
    (Data.list ((sortRows (selected a A R hr rev quota t hd w draw h)).map Data.unary)).nodes ≤ N*(2*n*a.width+1) := by
  let I := selected a A R hr rev quota t hd w draw h
  let xs := samples draw
  have hsub : I ⊆ xs.toFinset := by simp [I,selected,xs,accumulate_eq]
  have hlen : I.card ≤ N := (card_le_card hsub).trans ((List.toFinset_card_le _).trans_eq (by simp [xs,samples]))
  have hsize := list_nodes_bound (sortRows I) Data.unary (2*n*a.width) (by
    intro y hy
    obtain ⟨x,hx⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp (hsub ((mem_sort _).mp hy)))
    rw [Data.unary_nodes,← hx]
    exact (draw x).isLt.le.trans_eq (WitnessMachine.domain_eq ..))
  exact hsize.trans (by simpa [sortRows] using Nat.mul_le_mul_right (2*n*a.width+1) hlen)

/-- Starting with one serialized mask family and witness vector from the
sampler, the machine computes the input of the actual search in either pass. -/
theorem pass_refinement (a : Incidences.Array G) (A R : Finset ℕ) (ha : A⊆a.allSlots) (hR : R⊆A) (rev : Bool)
    (quota t K : ℕ) (hd : 0<a.width) {k N : ℕ} (w : Tape (a.columns A rev).card (Tape k (Fin a.width)))
    (draw : Tape N (Fin (WitnessMachine.domain n a.width))) (s : Store 35) (hin : PassInputs a A R rev t w draw s)
    (h : Hidden G) (heap : HeapState 35) (hs : StoreRep heap s) (hh : heap.heap.Bounded)
    (bits : ℕ → Bool) (tape : ℕ → Fin 2) (i q : ℕ) :
    let hr := hR.trans ha
    let I := selected a A R hr rev quota t hd w draw h
    let actual := wordResult h heap a.edges.length a.width t k N tape i q
    let z := Model.run h bits (a.masked R (padding n a.width) hr rev quota t K (maskFamily a A rev hd w)
      (fun x => WitnessMachine.item n a.width (draw x))) i
    let next := Model.run h bits ((a.layout R hr rev quota).search I K) i
    actual.value.pc.val = pass.codeSize ∧ actual.nextBit = i ∧
      actual.value.state.readData (N*(2*n*a.width+1)) (actual.value.state.regs 33) = Data.list ((sortRows I).map Data.unary) ∧
      z.value = next.value ∧ z.bits = next.bits ∧ q+z.queries = actual.queries+next.queries := by
  obtain ⟨out,c,ho,hc,h33⟩ := pass_exec a A R ha hR rev quota t hd w draw s hin h tape i q
  obtain ⟨hpc,hi,hq,g,hg,hrep⟩ := ho.compile_words (by decide) heap hs hh _ hc
  have hmem := (representedWord_readData g out _ hg hrep 33 (N*(2*n*a.width+1)) (by
    rw [h33]; exact selected_nodes ..)).trans h33
  have he := maskDraws_run (a.layout R (hR.trans ha) rev quota) h bits i R (a.columnSlot R (hR.trans ha) rev quota)
    t (maskFamily a A rev hd w) (fun J => (a.layout R (hR.trans ha) rev quota).search J K) (samples draw) ∅
  have hd' : sampleList (fun x => WitnessMachine.item n a.width (draw x)) = samples draw := by simp [samples,sampleList,WitnessMachine.item_val]
  dsimp only
  rw [Array.masked,hd',he]
  exact ⟨hpc,hi,hmem,rfl,rfl,by unfold wordResult; rw [hq]; exact Nat.add_assoc .. |>.symm⟩

theorem weighted_budget (heap : HeapState 35) (n m D t k N : ℕ) :
    let b := passBudget n m D t k N
    RAM.weightedInstructionBudget (RAM.wordWidth (pass.compilationBound heap b)) (8*b) ≤
      8*b*(heap.heap.length+8*b+pass.codeSize+39) := by
  dsimp only; unfold RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul_left
  have hh := Nat.log2_le_self (pass.compilationBound heap (passBudget n m D t k N))
  dsimp only [Block.compilationBound] at hh ⊢
  omega

end OptimalSorting.WitnessFilterMachine
