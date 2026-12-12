import GeneralizedSorting.QueryRamBlocks
import GeneralizedSorting.RandomCompileCoin

namespace GeneralizedSorting.QueryRAM

/-- Convert a raw response bit into a represented Boolean using ordinary
branch, clear and pair-allocation instructions. -/
def answerCode {R : ℕ} (r : Fin R) (start continuation : ℕ) : Program (R + 1) :=
  [pureInstruction (.branchZero r.castSucc continuation (start + 1)),
   pureInstruction (.action (.zero r.castSucc) (start + 2))] ++
    (RAM.assemble (RAM.compileHeapOp (.pair r r r)) (start + 2) continuation).map pureInstruction

theorem answerCode_length {R : ℕ} (r : Fin R) (start continuation : ℕ) :
    (answerCode r start continuation).length = 6 := by
  simp [answerCode, RAM.assemble_length, RAM.compileHeapOp]

theorem answerCode_exec {N R : ℕ} (G : Input N) [DecidableRel G.Adj] (oracle : Query G → Bool)
    (r : Fin R) (b : Fin 2) (s : Machine.Store R) (p : Program (R + 1)) (start continuation : ℕ)
    (hc : Contains p start (answerCode r start continuation))
    (h : Machine.HeapState R) (hr : Machine.StoreRep h s) (tape : ℕ → Fin 2) (offset queries : ℕ) :
    ∃ out cost, Steps G p oracle tape cost
      ⟨⟨start, RandomRAM.writeBit r.castSucc b (RAM.encodeHeap h)⟩, offset, queries⟩
      ⟨⟨continuation, RAM.encodeHeap out⟩, offset, queries⟩ ∧
      Machine.StoreRep out (Function.update s r (Machine.Data.unary b.val)) ∧ cost ≤ 6 := by
  have hp0 : p[start]? = some (pureInstruction (.branchZero r.castSucc continuation (start + 1))) := hc.head
  have hp1 : p[start + 1]? = some (pureInstruction (.action (.zero r.castSucc) (start + 2))) := hc.tail.head
  have hpair : Contains p (start + 2)
      ((RAM.assemble (RAM.compileHeapOp (.pair r r r)) (start + 2) continuation).map pureInstruction) := by
    simpa only [Nat.add_assoc] using hc.tail.tail
  have hb : b = 0 ∨ b = 1 := by have := b.isLt; omega
  rcases hb with hb | hb
  · subst b
    let out := (Machine.Op.clear r).heapApply h
    refine ⟨out, 1, ?_, ?_, by omega⟩
    · refine Steps.succ ?_ (Steps.zero _)
      have hz : (RandomRAM.writeBit r.castSucc 0 (RAM.encodeHeap h)).regs r.castSucc = 0 := by
        simp [RandomRAM.writeBit]
      simp only [step, hp0, pureInstruction, RandomRAM.pureNext, hz, if_true, Option.map_some]
      rw [RandomRAM.writeBit_zero_heap]
    · simpa only [Fin.val_zero, Machine.Data.unary, Machine.Op.apply] using
        (Machine.Op.clear r).heapApply_rep h s hr
  · subst b
    let cleared := (Machine.Op.clear r).heapApply h
    let out := (Machine.Op.pair r r r).heapApply cleared
    have hs := RAM.assemble_steps (RAM.compileHeapOp (.pair r r r)) (start + 2) continuation
      (RandomRAM.erase (erase p)) (by simp [RAM.compileHeapOp]) hpair.erase_pure (RAM.encodeHeap cleared)
    rw [RAM.compileHeapOp_execute] at hs
    have hpairs := pure_steps G p oracle hs tape offset queries
    refine ⟨out, 6, ?_, ?_, by omega⟩
    · refine Steps.succ
        (t := ⟨⟨start + 1, RandomRAM.writeBit r.castSucc 1 (RAM.encodeHeap h)⟩, offset, queries⟩) ?_
        (Steps.succ (t := ⟨⟨start + 2, RAM.encodeHeap cleared⟩, offset, queries⟩) ?_ hpairs)
      · simp [step, hp0, pureInstruction, RandomRAM.pureNext, RandomRAM.writeBit]
      · simp [step, hp1, pureInstruction, RandomRAM.pureNext, RandomRAM.writeBit_clear_heap, cleared]
    · have hcRep := (Machine.Op.clear r).heapApply_rep h s hr
      have hoRep := (Machine.Op.pair r r r).heapApply_rep cleared ((Machine.Op.clear r).apply s) hcRep
      simpa [Machine.Op.apply, Machine.Data.unary, Function.update_idem] using hoRep

end GeneralizedSorting.QueryRAM
