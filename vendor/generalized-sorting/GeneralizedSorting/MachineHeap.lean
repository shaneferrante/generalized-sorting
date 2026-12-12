import GeneralizedSorting.MachineData

/-! Explicit heap addresses. Address zero is nil; address i+1 names cell i.
Pair creation appends one cell containing two addresses, so sharing never
requires expanding or copying the represented tree. -/

namespace GeneralizedSorting.Machine

abbrev Heap := List (ℕ × ℕ)

def Heap.fetch (H : Heap) (r : ℕ) : ℕ × ℕ :=
  if r = 0 then (0, 0) else H[r - 1]?.getD (0, 0)

inductive Represents (H : Heap) : ℕ → Data → Prop
  | nil : Represents H 0 .nil
  | pair {i l r a b} : H[i]? = some (l, r) → Represents H l a → Represents H r b →
      Represents H (i + 1) (.pair a b)

theorem Represents.ref_le {H : Heap} {r : ℕ} {a : Data} (h : Represents H r a) : r ≤ H.length := by
  cases h with
  | nil => omega
  | @pair i l r a b hi hl hr =>
    have hh := (List.getElem?_eq_some_iff.mp hi).1
    omega

theorem Represents.append {H : Heap} {r : ℕ} {a : Data} (h : Represents H r a) (extra : Heap) :
    Represents (H ++ extra) r a := by
  induction h with
  | nil => exact Represents.nil
  | pair hi hl hr ihl ihr =>
    apply Represents.pair _ ihl ihr
    rw [List.getElem?_append]
    simp only [(List.getElem?_eq_some_iff.mp hi).1, if_true, hi]

theorem Represents.left {H : Heap} {r : ℕ} {a : Data} (h : Represents H r a) :
    Represents H (H.fetch r).1 a.left := by
  cases h with
  | nil => exact Represents.nil
  | pair hi hl hr => simpa [Heap.fetch, hi, Data.left] using hl

theorem Represents.right {H : Heap} {r : ℕ} {a : Data} (h : Represents H r a) :
    Represents H (H.fetch r).2 a.right := by
  cases h with
  | nil => exact Represents.nil
  | pair hi hl hr => simpa [Heap.fetch, hi, Data.right] using hr

theorem Represents.zero_iff {H : Heap} {r : ℕ} {a : Data} (h : Represents H r a) : r = 0 ↔ a = .nil := by
  cases h <;> simp

structure HeapState (R : ℕ) where
  heap : Heap
  regs : Fin R → ℕ

def StoreRep {R : ℕ} (h : HeapState R) (s : Store R) : Prop :=
  ∀ i, Represents h.heap (h.regs i) (s i)

def Op.heapApply {R : ℕ} : Op R → HeapState R → HeapState R
  | .clear d, h => ⟨h.heap, Function.update h.regs d 0⟩
  | .copy d a, h => ⟨h.heap, Function.update h.regs d (h.regs a)⟩
  | .pair d a b, h => ⟨h.heap ++ [(h.regs a, h.regs b)], Function.update h.regs d (h.heap.length + 1)⟩
  | .left d a, h => ⟨h.heap, Function.update h.regs d (h.heap.fetch (h.regs a)).1⟩
  | .right d a, h => ⟨h.heap, Function.update h.regs d (h.heap.fetch (h.regs a)).2⟩

theorem Op.heapApply_rep {R : ℕ} (op : Op R) (h : HeapState R) (s : Store R) (hr : StoreRep h s) :
    StoreRep (op.heapApply h) (op.apply s) := by
  intro i
  cases op with
  | clear d =>
    by_cases he : i = d
    · subst i; simpa [heapApply, apply] using (Represents.nil (H := h.heap))
    · simpa [heapApply, apply, he] using hr i
  | copy d a =>
    by_cases he : i = d
    · subst i; simpa [heapApply, apply] using hr a
    · simpa [heapApply, apply, he] using hr i
  | pair d a b =>
    by_cases he : i = d
    · subst i
      simp only [heapApply, apply, Function.update_self]
      apply Represents.pair (l := h.regs a) (r := h.regs b)
      · simp
      · exact (hr a).append _
      · exact (hr b).append _
    · simpa [heapApply, apply, he] using (hr i).append [(h.regs a, h.regs b)]
  | left d a =>
    by_cases he : i = d
    · subst i; simpa [heapApply, apply] using (hr a).left
    · simpa [heapApply, apply, he] using hr i
  | right d a =>
    by_cases he : i = d
    · subst i; simpa [heapApply, apply] using (hr a).right
    · simpa [heapApply, apply, he] using hr i

theorem Op.heapApply_growth {R : ℕ} (op : Op R) (h : HeapState R) :
    h.heap.length ≤ (op.heapApply h).heap.length ∧ (op.heapApply h).heap.length ≤ h.heap.length + 1 := by
  cases op <;> simp [heapApply]

theorem StoreRep.refs_bound {R : ℕ} {h : HeapState R} {s : Store R} (hr : StoreRep h s) :
    ∀ i, h.regs i ≤ h.heap.length := fun i => (hr i).ref_le

structure HeapConfig (R : ℕ) where
  pending : List (Code R)
  state : HeapState R

def heapStep {R : ℕ} : HeapConfig R → Option (HeapConfig R)
  | ⟨[], _⟩ => none
  | ⟨.skip :: rest, h⟩ => some ⟨rest, h⟩
  | ⟨.op op :: rest, h⟩ => some ⟨rest, op.heapApply h⟩
  | ⟨.seq a b :: rest, h⟩ => some ⟨a :: b :: rest, h⟩
  | ⟨.branch r a b :: rest, h⟩ =>
      if h.regs r = 0 then some ⟨a :: rest, h⟩ else some ⟨b :: rest, h⟩
  | ⟨.loop r body :: rest, h⟩ =>
      if h.regs r = 0 then some ⟨rest, h⟩ else some ⟨body :: .loop r body :: rest, h⟩

def heapRun {R : ℕ} : ℕ → HeapConfig R → HeapConfig R
  | 0, s => s
  | fuel + 1, s => match heapStep s with
      | none => s
      | some t => heapRun fuel t

def ConfigRep {R : ℕ} (h : HeapConfig R) (s : Config R) : Prop :=
  h.pending = s.pending ∧ StoreRep h.state s.store

end GeneralizedSorting.Machine
