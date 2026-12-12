import GeneralizedSorting.MachineRegisters
import GeneralizedSorting.MachineWrite

namespace GeneralizedSorting.Machine

def writeInitial (k : ℕ) (xs : List Data) (value : Data) : Store 5 :=
  ![Data.unary k, Data.list xs, value, .nil, .nil]

theorem register_read_code {R : ℕ} (rf : RegisterFile R) (i : Fin R) :
    ∃ out, Exec lookupCode (lookupInitial i.val (rf.values.map Data.unary)) out (4 * i.val + 3) ∧
      out 2 = Data.unary (rf.read i) ∧ 4 * i.val + 3 ≤ 4 * R + 3 := by
  obtain ⟨out, he, ho, _, _⟩ := lookupCode_exec i.val (rf.values.map Data.unary)
    (lookupInitial i.val (rf.values.map Data.unary)) rfl rfl
  refine ⟨out, he, ho.trans ?_, by omega⟩
  simp only [List.getElem?_map, RegisterFile.read]
  cases rf.values[i.val]? <;> rfl

theorem register_write_code {R : ℕ} (rf : RegisterFile R) (i : Fin R) (value : ℕ) :
    ∃ out, Exec writeCode (writeInitial i.val (rf.values.map Data.unary) (Data.unary value)) out (14 * i.val + 9) ∧
      out 1 = Data.list ((rf.write i value).values.map Data.unary) ∧ 14 * i.val + 9 ≤ 14 * R + 9 := by
  have hi : i.val < (rf.values.map Data.unary).length := by simp [rf.length]
  obtain ⟨out, he, ho⟩ := writeCode_set_exec i.val (rf.values.map Data.unary) (Data.unary value)
    (writeInitial i.val (rf.values.map Data.unary) (Data.unary value)) hi rfl rfl rfl
  refine ⟨out, he, ?_, by omega⟩
  simpa [RegisterFile.write, List.map_set] using ho

def cellData (p : ℕ × ℕ) : Data := .pair (Data.unary p.1) (Data.unary p.2)

def heapFetchCode : Code 3 := .branch 0 (.op (.clear 2))
  (.seq (.op (.right 0 0)) lookupCode)

theorem lookup_cell_components (H : Heap) (k : ℕ) :
    ((H.map cellData)[k]?.getD .nil).left = Data.unary (H[k]?.getD (0, 0)).1 ∧
    ((H.map cellData)[k]?.getD .nil).right = Data.unary (H[k]?.getD (0, 0)).2 := by
  simp only [List.getElem?_map]
  cases H[k]? <;> simp [cellData, Data.left, Data.right, Data.unary]

theorem heapFetchCode_exec (H : Heap) (r : ℕ) (s : Store 3)
    (h0 : s 0 = Data.unary r) (h1 : s 1 = Data.list (H.map cellData)) :
    ∃ out, Exec heapFetchCode s out (4 * r + 2) ∧
      (out 2).left = Data.unary (H.fetch r).1 ∧ (out 2).right = Data.unary (H.fetch r).2 := by
  cases r with
  | zero =>
    refine ⟨(Op.clear (2 : Fin 3)).apply s, Exec.branch_nil h0 (Exec.op _ _), ?_, ?_⟩ <;>
      simp [Op.apply, Heap.fetch, Data.left, Data.right, Data.unary]
  | succ k =>
    let t := (Op.right (0 : Fin 3) 0).apply s
    have ht0 : t 0 = Data.unary k := by simp [t, Op.apply, h0, Data.unary, Data.right]
    have ht1 : t 1 = Data.list (H.map cellData) := by simpa [t, Op.apply] using h1
    obtain ⟨out, he, ho, _, _⟩ := lookupCode_exec k (H.map cellData) t ht0 ht1
    refine ⟨out, ?_, ?_, ?_⟩
    · have hh := Exec.branch_pair (r := (0 : Fin 3)) (a := .op (.clear 2))
        (by simpa only [Data.unary] using h0) (Exec.seq (Exec.op (.right 0 0) s) he)
      convert hh using 1
      omega
    · rw [ho]
      simpa [Heap.fetch] using (lookup_cell_components H k).1
    · rw [ho]
      simpa [Heap.fetch] using (lookup_cell_components H k).2

theorem heapFetchCode_bound (H : Heap) (r : ℕ) (hr : r ≤ H.length) :
    4 * r + 2 ≤ 4 * H.length + 2 := by omega

end GeneralizedSorting.Machine
