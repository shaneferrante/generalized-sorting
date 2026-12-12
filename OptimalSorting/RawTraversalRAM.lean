import OptimalSorting.RawTraversalMachine

namespace OptimalSorting.RawTraversalMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine SearchProgram.Layout TraversalStepMachine
variable {n : ℕ} {G : Graph n}

theorem trace_subset (p : SearchProgram.Layout G) (h : Hidden G) (cap : ℕ) (ys : List ℕ) (A T S : Finset ℕ)
    (hs : (trace p h cap ys (A,T)).1 = some S) : S ⊆ A∪ys.toFinset := by
  induction ys generalizing A T with
  | nil => simp_all [trace]
  | cons y ys ih =>
    by_cases ha : p.active A T y
    · by_cases hk : A.card<cap
      · simp only [trace,step,if_pos ha,if_pos hk] at hs
        simpa using ih _ _ hs
      · simp [trace,step,ha,hk] at hs
    · simp only [trace,step,if_neg ha] at hs
      intro j hj
      rcases mem_union.mp (ih _ _ hs hj) with hA | hl
      · exact mem_union_left _ hA
      · exact mem_union_right _ (List.mem_toFinset.mpr (.tail _ (List.mem_toFinset.mp hl)))

def size (limit count : ℕ) := 1 + count*(limit+1)

theorem encode_nodes (p : SearchProgram.Layout G) (h : Hidden G) (cap limit : ℕ) (ys : List ℕ)
    (bound : ∀ y∈ys, y≤limit) : (encodeSet (trace p h cap ys (∅,∅)).1).nodes ≤ size limit ys.length := by
  cases hz : (trace p h cap ys (∅,∅)).1 with
  | none => exact Nat.zero_le _
  | some S =>
    have hs : S⊆ys.toFinset := by simpa using trace_subset p h cap ys ∅ ∅ S hz
    have hh := list_nodes_bound (sortRows S) Data.unary limit (fun y hy => (Data.unary_nodes y).le.trans
      (bound y (List.mem_toFinset.mp (hs ((mem_sort _).mp hy)))))
    have hl := (card_le_card hs).trans (List.toFinset_card_le ys)
    have hm := Nat.mul_le_mul_right (limit+1) hl
    simp only [sortRows,length_sort] at hh
    change 1+(Data.list ((S.sort (· ≤ ·)).map Data.unary)).nodes+0 ≤ 1+_; omega

def wordResult (h : Hidden G) (heap : HeapState 34) (m quota count : ℕ) (tape : ℕ → Fin 2) (i q : ℕ) :=
  code.wordResult (Repair.graph G) 0 1 13 heap (budget n m quota count) (fun e => e.answer (Repair.hidden h)) tape i q

theorem raw_refinement {α : Type} (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool)
    (quota K : ℕ) (ys : List ℕ) (bound : ∀ y∈ys, y≤B n a.edges.length) (h : Hidden G) (s : Store 34)
    (hs : Tables a R rev s) (hq : s 30 = Data.unary quota) (hK : s 29 = Data.unary K) (hy : s 31 = Data.list (ys.map Data.unary))
    (failure : Model.Program G α) (finish : Finset ℕ → Model.Program G α) (bits : ℕ → Bool)
    (heap : HeapState 34) (hrep : StoreRep heap s) (hh : heap.heap.Bounded) (tape : ℕ → Fin 2) (i q : ℕ) :
    let p := a.layout R hr rev quota
    let z := trace p h K ys (∅,∅)
    let next := Model.run h bits (z.1.elim failure finish) i
    let source := Model.run h bits (p.raw K failure finish ys ∅ ∅) i
    let r := wordResult h heap a.edges.length quota ys.length tape i q
    r.value.pc.val = code.codeSize ∧ r.nextBit = i ∧
      r.value.state.readData (size (B n a.edges.length) ys.length) (r.value.state.regs 33) = encodeSet z.1 ∧
      source.value = next.value ∧ source.bits = next.bits ∧ q+source.queries = r.queries+next.queries := by
  obtain ⟨out,c,ho,hc,h33⟩ := code_exec a R hr rev quota K ys bound h s hs hq hK hy tape i q
  obtain ⟨hpc,hi,he,g,hg,rep⟩ := ho.compile_words (by decide) heap hrep hh _ hc
  have hm := (representedWord_readData g out _ hg rep 33 _ (h33 ▸ encode_nodes _ h K _ ys bound)).trans h33
  dsimp only; rw [trace_run]
  exact ⟨hpc,hi,hm,rfl,rfl,by unfold wordResult; rw [he]; exact (Nat.add_assoc ..).symm⟩

end OptimalSorting.RawTraversalMachine
