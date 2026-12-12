import GeneralizedSorting.RandomRamWords
import GeneralizedSorting.BitTapeSegment

namespace GeneralizedSorting.RandomRAM

/-- Fixed sixteen-instruction generator. Input register 0 holds a unary count;
register 1 receives the reversed list of generated bits, represented by shared
nil/one cells. Register 4 is the existing heap allocation pointer. -/
def tapeProgram : Program 5 := [
  .pure (.action (.zero 1) 1),
  .pure (.action (.zero 2) 2),
  .pure (.action (.store .left 4 2) 3),
  .pure (.action (.store .right 4 2) 4),
  .pure (.action (.copy 3 4) 5),
  .pure (.action (.increment 4 4) 6),
  .pure (.branchZero 0 15 7),
  .flip 2 8,
  .pure (.branchZero 2 10 9),
  .pure (.action (.copy 2 3) 10),
  .pure (.action (.store .left 4 2) 11),
  .pure (.action (.store .right 4 1) 12),
  .pure (.action (.copy 1 4) 13),
  .pure (.action (.increment 4 4) 14),
  .pure (.action (.load .right 0 0) 6),
  .pure .halt]

def tapeCoinOp (b : Fin 2) : Machine.Op 4 := if b = 0 then .clear 2 else .copy 2 3

theorem writeBit_zero_heap {R : ℕ} (h : Machine.HeapState R) (r : Fin R) :
    writeBit r.castSucc 0 (RAM.encodeHeap h) = RAM.encodeHeap ((Machine.Op.clear r).heapApply h) := by
  apply congrArg₂ RAM.State.mk
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [RAM.encodeHeap, Machine.Op.heapApply]
    · simp [RAM.encodeHeap, Machine.Op.heapApply, Function.update_apply]
  · rfl

theorem writeBit_copy_heap {R : ℕ} (h : Machine.HeapState R) (r a : Fin R) (ha : a ≠ r) (b : Fin 2) :
    (RAM.Op.copy r.castSucc a.castSucc).apply (writeBit r.castSucc b (RAM.encodeHeap h)) =
      RAM.encodeHeap ((Machine.Op.copy r a).heapApply h) := by
  apply congrArg₂ RAM.State.mk
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [writeBit, RAM.encodeHeap, Machine.Op.heapApply]
    · by_cases hj : j = r <;>
        simp [writeBit, RAM.encodeHeap, Machine.Op.heapApply, Function.update_apply, ha, hj]
  · rfl

theorem tape_coin_steps (h : Machine.HeapState 4) (tape : ℕ → Fin 2) (offset : ℕ) :
    ∃ cost, cost ≤ 3 ∧ Steps tapeProgram tape cost
      (⟨7, RAM.encodeHeap h⟩, offset)
      (⟨10, RAM.encodeHeap ((tapeCoinOp (tape offset)).heapApply h)⟩, offset + 1) := by
  have hb : tape offset = 0 ∨ tape offset = 1 := by have := (tape offset).isLt; omega
  rcases hb with hb | hb
  · refine ⟨2, by omega, Steps.succ (t := (⟨8, writeBit 2 0 (RAM.encodeHeap h)⟩, offset + 1)) ?_
      (Steps.succ ?_ (Steps.zero _))⟩
    · simp [step, tapeProgram, hb]
    · rw [hb]
      change some ((⟨10, writeBit 2 0 (RAM.encodeHeap h)⟩ : RAM.Config 5), offset + 1) =
        some (⟨10, RAM.encodeHeap ((Machine.Op.clear 2).heapApply h)⟩, offset + 1)
      exact congrArg (fun state : RAM.State 5 => some ((⟨10, state⟩ : RAM.Config 5), offset + 1))
        (writeBit_zero_heap h 2)
  · refine ⟨3, by omega, Steps.succ (t := (⟨8, writeBit 2 1 (RAM.encodeHeap h)⟩, offset + 1)) ?_
      (Steps.succ (t := (⟨9, writeBit 2 1 (RAM.encodeHeap h)⟩, offset + 1)) ?_
        (Steps.succ ?_ (Steps.zero _)))⟩
    · simp [step, tapeProgram, hb]
    · simp [step, tapeProgram, pureNext, writeBit]
    · rw [hb]
      change some ((⟨10, (RAM.Op.copy 2 3).apply (writeBit 2 1 (RAM.encodeHeap h))⟩ : RAM.Config 5), offset + 1) =
        some (⟨10, RAM.encodeHeap ((Machine.Op.copy 2 3).heapApply h)⟩, offset + 1)
      exact congrArg (fun state : RAM.State 5 => some ((⟨10, state⟩ : RAM.Config 5), offset + 1))
        (writeBit_copy_heap h 2 3 (by decide) 1)

def tapeBodyHeap (h : Machine.HeapState 4) : Machine.HeapState 4 :=
  (Machine.Op.right 0 0).heapApply ((Machine.Op.pair 1 2 1).heapApply h)

theorem tape_body_steps (h : Machine.HeapState 4) (tape : ℕ → Fin 2) (offset : ℕ) :
    Steps tapeProgram tape 5 (⟨10, RAM.encodeHeap h⟩, offset)
      (⟨6, RAM.encodeHeap (tapeBodyHeap h)⟩, offset) := by
  let ops := RAM.compileHeapOp (Machine.Op.pair (1 : Fin 4) 2 1) ++
    RAM.compileHeapOp (Machine.Op.right (0 : Fin 4) 0)
  have hc : RAM.Contains (erase tapeProgram) 10 (RAM.assemble ops 10 6) := by
    intro i hi
    change i < 5 at hi
    interval_cases i <;> rfl
  have hh := RAM.assemble_steps ops 10 6 (erase tapeProgram) (by decide) hc (RAM.encodeHeap h)
  simp only [ops, RAM.execute_append, RAM.compileHeapOp_execute] at hh
  exact pure_steps hh tape offset

def tapeInitCode : Machine.Code 4 :=
  .seq (.op (.clear 1)) (.seq (.op (.clear 2)) (.op (.pair 3 2 2)))

def tapeInitStore (s : Machine.Store 4) : Machine.Store 4 :=
  (Machine.Op.pair 3 2 2).apply ((Machine.Op.clear 2).apply ((Machine.Op.clear 1).apply s))

theorem tapeInitCode_exec (s : Machine.Store 4) : Machine.Exec tapeInitCode s (tapeInitStore s) 5 :=
  Machine.Exec.seq (Machine.Exec.op _ _) (Machine.Exec.seq (Machine.Exec.op _ _) (Machine.Exec.op _ _))

theorem tape_init_steps (h : Machine.HeapState 4) (s : Machine.Store 4) (hr : Machine.StoreRep h s)
    (tape : ℕ → Fin 2) (offset : ℕ) :
    ∃ out cost, Steps tapeProgram tape cost (⟨0, RAM.encodeHeap h⟩, offset)
      (⟨6, RAM.encodeHeap out⟩, offset) ∧ Machine.StoreRep out (tapeInitStore s) ∧ cost ≤ 20 := by
  have hc : RAM.Contains (erase tapeProgram) 0 (RAM.compile tapeInitCode 0 6) := by
    intro i hi
    change i < 6 at hi
    interval_cases i <;> rfl
  obtain ⟨out, cost, hs, ho, hb⟩ := RAM.compile_exec (tapeInitCode_exec s) (erase tapeProgram) 0 6 hc h hr
  exact ⟨out, cost, pure_steps hs tape offset, ho, hb⟩

theorem tapeProgram_label_bound : tapeProgram.LabelBound 15 := by
  intro i hi
  simp only [tapeProgram, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Instruction.LabelBound, RAM.Instruction.LabelBound]

theorem tapeProgram_halt (s : RAM.State 5) (tape : ℕ → Fin 2) (offset : ℕ) :
    step tapeProgram tape (⟨15, s⟩, offset) = none := rfl

end GeneralizedSorting.RandomRAM
