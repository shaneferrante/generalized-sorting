import GeneralizedSorting.RandomCompile

namespace GeneralizedSorting.RandomRAM

theorem writeBit_clear_heap {R : ℕ} (h : Machine.HeapState R) (r : Fin R) (b : Fin 2) :
    (RAM.Op.zero r.castSucc).apply (writeBit r.castSucc b (RAM.encodeHeap h)) =
      RAM.encodeHeap ((Machine.Op.clear r).heapApply h) := by
  rw [← writeBit_zero_heap h r]
  simp [RAM.Op.apply, writeBit, Function.update_idem]

theorem coinCode_exec {R : ℕ} (r : Fin R) (s : Machine.Store R)
    (p : Program (R + 1)) (start continuation : ℕ) (hc : Contains p start (coinCode r start continuation))
    (h : Machine.HeapState R) (hr : Machine.StoreRep h s) (tape : ℕ → Fin 2) (offset : ℕ) :
    ∃ out cost, Steps p tape cost (⟨start, RAM.encodeHeap h⟩, offset)
      (⟨continuation, RAM.encodeHeap out⟩, offset + 1) ∧
      Machine.StoreRep out (Function.update s r (Machine.Data.unary (tape offset).val)) ∧ cost ≤ 7 := by
  have hp0 : p[start]? = some (.flip r.castSucc (start + 1)) := hc.head
  have hp1 : p[start + 1]? = some (.pure (.branchZero r.castSucc continuation (start + 2))) := hc.tail.head
  have hp2 : p[start + 2]? = some (.pure (.action (.zero r.castSucc) (start + 3))) := by
    simpa only [Nat.add_assoc] using hc.tail.tail.head
  have hpair : Contains p (start + 3)
      ((RAM.assemble (RAM.compileHeapOp (.pair r r r)) (start + 3) continuation).map Instruction.pure) := by
    simpa only [Nat.add_assoc] using hc.tail.tail.tail
  have hb : tape offset = 0 ∨ tape offset = 1 := by have := (tape offset).isLt; omega
  rcases hb with hb | hb
  · let out := (Machine.Op.clear r).heapApply h
    refine ⟨out, 2, ?_, ?_, by omega⟩
    · refine Steps.succ (t := (⟨start + 1, writeBit r.castSucc 0 (RAM.encodeHeap h)⟩, offset + 1))
        (by simp [step, hp0, hb]) (Steps.succ ?_ (Steps.zero _))
      have hz : (writeBit r.castSucc 0 (RAM.encodeHeap h)).regs r.castSucc = 0 := by simp [writeBit]
      simp only [step, hp1, pureNext, hz, Option.map_some]
      rw [writeBit_zero_heap]
      rfl
    · simpa only [hb, Fin.val_zero, Machine.Data.unary, Machine.Op.apply] using
        (Machine.Op.clear r).heapApply_rep h s hr
  · let cleared := (Machine.Op.clear r).heapApply h
    let out := (Machine.Op.pair r r r).heapApply cleared
    have hs := RAM.assemble_steps (RAM.compileHeapOp (.pair r r r)) (start + 3) continuation
      (erase p) (by simp [RAM.compileHeapOp]) hpair.erase_pure (RAM.encodeHeap cleared)
    rw [RAM.compileHeapOp_execute] at hs
    have hsteps := pure_steps hs tape (offset + 1)
    refine ⟨out, 7, ?_, ?_, by omega⟩
    · refine Steps.succ (t := (⟨start + 1, writeBit r.castSucc 1 (RAM.encodeHeap h)⟩, offset + 1))
        (by simp [step, hp0, hb])
        (Steps.succ (t := (⟨start + 2, writeBit r.castSucc 1 (RAM.encodeHeap h)⟩, offset + 1)) ?_
          (Steps.succ (t := (⟨start + 3, RAM.encodeHeap cleared⟩, offset + 1)) ?_ hsteps))
      · simp [step, hp1, pureNext, writeBit]
      · simp [step, hp2, pureNext, writeBit_clear_heap, cleared]
    · have hcRep := (Machine.Op.clear r).heapApply_rep h s hr
      have hoRep := (Machine.Op.pair r r r).heapApply_rep cleared ((Machine.Op.clear r).apply s) hcRep
      simpa [hb, Machine.Op.apply, Machine.Data.unary, Function.update_idem] using hoRep

end GeneralizedSorting.RandomRAM
