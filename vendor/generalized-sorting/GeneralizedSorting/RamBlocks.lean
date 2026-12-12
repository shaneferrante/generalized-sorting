import GeneralizedSorting.RamMachine

namespace GeneralizedSorting.RAM

/-- A code block occurs at the stated address in the immutable instruction array. -/
def Contains {R : ℕ} (program : Program R) (start : ℕ) (block : Program R) : Prop :=
  ∀ i, i < block.length → program[start + i]? = block[i]?

theorem Contains.head {R : ℕ} {p : Program R} {start : ℕ} {op : Instruction R} {rest : Program R}
    (h : Contains p start (op :: rest)) : p[start]? = some op := by
  simpa using h 0 (by simp)

theorem Contains.tail {R : ℕ} {p : Program R} {start : ℕ} {op : Instruction R} {rest : Program R}
    (h : Contains p start (op :: rest)) : Contains p (start + 1) rest := by
  intro i hi
  have hh := h (i + 1) (by simpa using hi)
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

theorem Contains.append_left {R : ℕ} {p a b : Program R} {start : ℕ}
    (h : Contains p start (a ++ b)) : Contains p start a := by
  intro i hi
  have hh := h i (by simp; omega)
  simpa only [List.getElem?_append_left hi] using hh

theorem Contains.append_right {R : ℕ} {p a b : Program R} {start : ℕ}
    (h : Contains p start (a ++ b)) : Contains p (start + a.length) b := by
  intro i hi
  have hh := h (a.length + i) (by simp; omega)
  simpa only [List.getElem?_append_right (Nat.le_add_right a.length i), Nat.add_sub_cancel_left,
    Nat.add_assoc] using hh

theorem contains_prefix {R : ℕ} (before block after : Program R) :
    Contains (before ++ block ++ after) before.length block := by
  intro i hi
  simp only [List.append_assoc, List.getElem?_append_right (Nat.le_add_right before.length i),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi]

theorem assemble_steps {R : ℕ} (ops : List (Op R)) (start continuation : ℕ) (p : Program R)
    (hne : ops ≠ []) (h : Contains p start (assemble ops start continuation)) (s : State R) :
    Steps p ops.length ⟨start, s⟩ ⟨continuation, execute ops s⟩ := by
  induction ops using List.twoStepInduction generalizing start s with
  | nil => exact False.elim (hne rfl)
  | singleton op =>
    have hh : p[start]? = some (.action op continuation) := h.head
    exact Steps.succ (by simp [step, hh, execute]) (Steps.zero _)
  | cons_cons op next rest ih0 ih1 =>
    have hh : p[start]? = some (.action op (start + 1)) := h.head
    have ht : Contains p (start + 1) (assemble (next :: rest) (start + 1) continuation) := h.tail
    have hi := ih1 next (start + 1) (by simp) ht (op.apply s)
    simpa only [List.length_cons, execute] using Steps.succ (by simp [step, hh]) hi

end GeneralizedSorting.RAM
