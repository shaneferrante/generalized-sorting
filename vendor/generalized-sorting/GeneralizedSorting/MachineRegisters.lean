import GeneralizedSorting.MachineHeapBounds

/-! An actual finite register file. Function-valued stores occur only in the
proven decoding to the earlier semantic model, not in this implementation. -/

namespace GeneralizedSorting.Machine

structure RegisterFile (R : ℕ) where
  values : List ℕ
  length : values.length = R
  deriving DecidableEq, Repr

def RegisterFile.read {R : ℕ} (s : RegisterFile R) (i : Fin R) : ℕ := s.values[i.val]?.getD 0

def RegisterFile.write {R : ℕ} (s : RegisterFile R) (i : Fin R) (v : ℕ) : RegisterFile R :=
  ⟨s.values.set i.val v, by simpa using s.length⟩

theorem RegisterFile.read_write {R : ℕ} (s : RegisterFile R) (d : Fin R) (v : ℕ) (i : Fin R) :
    (s.write d v).read i = Function.update s.read d v i := by
  by_cases he : i = d
  · subst i
    simp [read, write, show d.val < s.values.length by rw [s.length]; exact d.isLt]
  · have hv : d.val ≠ i.val := by intro hh; exact he (Fin.ext hh.symm)
    simp [read, write, List.getElem?_set_ne hv, he]

def RegisterFile.ofFn {R : ℕ} (f : Fin R → ℕ) : RegisterFile R := ⟨List.ofFn f, by simp⟩

theorem RegisterFile.read_ofFn {R : ℕ} (f : Fin R → ℕ) (i : Fin R) :
    (RegisterFile.ofFn f).read i = f i := by
  simp [read, ofFn, i.isLt]

structure FiniteHeapState (R : ℕ) where
  heap : Heap
  registers : RegisterFile R
  deriving DecidableEq, Repr

def FiniteHeapState.decode {R : ℕ} (h : FiniteHeapState R) : HeapState R :=
  ⟨h.heap, h.registers.read⟩

def FiniteHeapState.encode {R : ℕ} (h : HeapState R) : FiniteHeapState R :=
  ⟨h.heap, RegisterFile.ofFn h.regs⟩

theorem FiniteHeapState.decode_encode {R : ℕ} (h : HeapState R) : (FiniteHeapState.encode h).decode = h := by
  rcases h with ⟨heap, regs⟩
  simp only [encode, decode]
  congr 1
  funext i
  exact RegisterFile.read_ofFn regs i

def Op.finiteApply {R : ℕ} : Op R → FiniteHeapState R → FiniteHeapState R
  | .clear d, h => ⟨h.heap, h.registers.write d 0⟩
  | .copy d a, h => ⟨h.heap, h.registers.write d (h.registers.read a)⟩
  | .pair d a b, h => ⟨h.heap ++ [(h.registers.read a, h.registers.read b)],
      h.registers.write d (h.heap.length + 1)⟩
  | .left d a, h => ⟨h.heap, h.registers.write d (h.heap.fetch (h.registers.read a)).1⟩
  | .right d a, h => ⟨h.heap, h.registers.write d (h.heap.fetch (h.registers.read a)).2⟩

theorem Op.finiteApply_decode {R : ℕ} (op : Op R) (h : FiniteHeapState R) :
    (op.finiteApply h).decode = op.heapApply h.decode := by
  have hw : ∀ d v, (h.registers.write d v).read = Function.update h.registers.read d v := by
    intro d v
    funext i
    exact RegisterFile.read_write h.registers d v i
  cases op <;> simp only [finiteApply, FiniteHeapState.decode, heapApply, hw]

structure FiniteConfig (R : ℕ) where
  pending : List (Code R)
  state : FiniteHeapState R
  deriving DecidableEq, Repr

def FiniteConfig.decode {R : ℕ} (s : FiniteConfig R) : HeapConfig R := ⟨s.pending, s.state.decode⟩

def finiteStep {R : ℕ} : FiniteConfig R → Option (FiniteConfig R)
  | ⟨[], _⟩ => none
  | ⟨.skip :: rest, h⟩ => some ⟨rest, h⟩
  | ⟨.op op :: rest, h⟩ => some ⟨rest, op.finiteApply h⟩
  | ⟨.seq a b :: rest, h⟩ => some ⟨a :: b :: rest, h⟩
  | ⟨.branch r a b :: rest, h⟩ =>
      if h.registers.read r = 0 then some ⟨a :: rest, h⟩ else some ⟨b :: rest, h⟩
  | ⟨.loop r body :: rest, h⟩ =>
      if h.registers.read r = 0 then some ⟨rest, h⟩ else some ⟨body :: .loop r body :: rest, h⟩

def finiteRun {R : ℕ} : ℕ → FiniteConfig R → FiniteConfig R
  | 0, s => s
  | fuel + 1, s => match finiteStep s with
      | none => s
      | some t => finiteRun fuel t

theorem finiteStep_decode {R : ℕ} (s : FiniteConfig R) :
    (finiteStep s).map FiniteConfig.decode = heapStep s.decode := by
  rcases s with ⟨pending, state⟩
  cases pending with
  | nil => rfl
  | cons code rest =>
    cases code with
    | skip => rfl
    | op op => simp [finiteStep, heapStep, FiniteConfig.decode, op.finiteApply_decode]
    | seq a b => rfl
    | branch r a b => simp only [finiteStep, heapStep, FiniteConfig.decode, FiniteHeapState.decode]; split <;> rfl
    | loop r body => simp only [finiteStep, heapStep, FiniteConfig.decode, FiniteHeapState.decode]; split <;> rfl

theorem finiteRun_decode {R : ℕ} (fuel : ℕ) (s : FiniteConfig R) :
    (finiteRun fuel s).decode = heapRun fuel s.decode := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    have hh := finiteStep_decode s
    cases hs : finiteStep s with
    | none =>
      simp only [hs, Option.map_none] at hh
      simp [finiteRun, hs, heapRun, ← hh]
    | some t =>
      simp only [hs, Option.map_some] at hh
      simpa [finiteRun, hs, heapRun, ← hh] using ih t

theorem Exec.finiteRun {R : ℕ} {code : Code R} {s t : Store R} {cost : ℕ}
    (he : Exec code s t cost) (h : FiniteHeapState R) (hr : StoreRep h.decode s) :
    let out := finiteRun cost ⟨[code], h⟩
    out.pending = [] ∧ StoreRep out.state.decode t ∧ out.state.heap.length ≤ h.heap.length + cost := by
  have hh := he.heapRun h.decode hr
  have hd := finiteRun_decode cost (⟨[code], h⟩ : FiniteConfig R)
  change (Machine.finiteRun cost ⟨[code], h⟩).decode = Machine.heapRun cost ⟨[code], h.decode⟩ at hd
  rw [← hd] at hh
  exact hh

end GeneralizedSorting.Machine
