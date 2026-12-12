import GeneralizedSorting.RamMachine

namespace GeneralizedSorting.Machine

theorem Heap.fetch_append_cell (H : Heap) (l r a : ℕ) :
    (H ++ [(l, r)]).fetch a = if a = H.length + 1 then (l, r) else H.fetch a := by
  cases a with
  | zero => simp [Heap.fetch]
  | succ i =>
    by_cases hi : i < H.length
    · have hn : i ≠ H.length := by omega
      simp [Heap.fetch, List.getElem?_append_left hi, hn]
    · by_cases he : i = H.length
      · subst i
        simp [Heap.fetch]
      · have hg : H.length < i := by omega
        have hn : i ≠ H.length := by omega
        simp [Heap.fetch, List.getElem?_append, hi, hn,
          List.getElem?_eq_none (by simp; omega : [(l,r)].length ≤ i - H.length)]

end GeneralizedSorting.Machine

namespace GeneralizedSorting.RAM
open Machine (Heap HeapState)

@[simp] theorem last_ne_castSucc {R : ℕ} (i : Fin R) : Fin.last R ≠ i.castSucc :=
  (Fin.castSucc_ne_last i).symm

def bankValue (bank : Bank) (p : ℕ × ℕ) : ℕ := match bank with | .left => p.1 | .right => p.2

/-- The final register stores the next unused positive heap address. -/
def encodeHeap {R : ℕ} (h : HeapState R) : State (R + 1) where
  regs := Fin.lastCases (h.heap.length + 1) h.regs
  memory bank a := bankValue bank (h.heap.fetch a)

def compileHeapOp {R : ℕ} : Machine.Op R → List (Op (R + 1))
  | .clear d => [.zero d.castSucc]
  | .copy d a => [.copy d.castSucc a.castSucc]
  | .left d a => [.load .left d.castSucc a.castSucc]
  | .right d a => [.load .right d.castSucc a.castSucc]
  | .pair d a b => [.store .left (Fin.last R) a.castSucc,
      .store .right (Fin.last R) b.castSucc, .copy d.castSucc (Fin.last R),
      .increment (Fin.last R) (Fin.last R)]

theorem compileHeapOp_length {R : ℕ} (op : Machine.Op R) :
    1 ≤ (compileHeapOp op).length ∧ (compileHeapOp op).length ≤ 4 := by
  cases op <;> simp [compileHeapOp]

theorem compileHeapOp_execute {R : ℕ} (op : Machine.Op R) (h : HeapState R) :
    execute (compileHeapOp op) (encodeHeap h) = encodeHeap (op.heapApply h) := by
  cases op with
  | clear d =>
    apply congrArg₂ State.mk
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [encodeHeap, Machine.Op.heapApply]
      · simp [encodeHeap, Machine.Op.heapApply, Function.update_apply]
    · rfl
  | copy d a =>
    apply congrArg₂ State.mk
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [encodeHeap, Machine.Op.heapApply]
      · simp [encodeHeap, Machine.Op.heapApply, Function.update_apply]
    · rfl
  | left d a =>
    apply congrArg₂ State.mk
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [encodeHeap, Machine.Op.heapApply]
      · simp [encodeHeap, Machine.Op.heapApply, Function.update_apply, bankValue]
    · rfl
  | right d a =>
    apply congrArg₂ State.mk
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [encodeHeap, Machine.Op.heapApply]
      · simp [encodeHeap, Machine.Op.heapApply, Function.update_apply, bankValue]
    · rfl
  | pair d a b =>
    apply congrArg₂ State.mk
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Op.apply, encodeHeap, Machine.Op.heapApply]
      · simp [Op.apply, encodeHeap, Machine.Op.heapApply, Function.update_apply]
    · funext bank address
      by_cases he : address = h.heap.length + 1 <;> cases bank <;>
        simp [Op.apply, encodeHeap, Machine.Op.heapApply,
          Machine.Heap.fetch_append_cell, bankValue, he]

end GeneralizedSorting.RAM
