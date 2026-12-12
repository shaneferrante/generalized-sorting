import GeneralizedSorting.QueryRamMachine
import GeneralizedSorting.RandomRamBlocks

namespace GeneralizedSorting.QueryRAM

def Contains {R : ℕ} (p : Program R) (start : ℕ) (block : Program R) : Prop :=
  ∀ i, i < block.length → p[start + i]? = block[i]?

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

theorem Contains.erase_base {R : ℕ} {p : Program R} {block : RandomRAM.Program R} {start : ℕ}
    (h : Contains p start (block.map Instruction.base)) : RandomRAM.Contains (erase p) start block := by
  intro i hi
  have hh := h i (by simpa using hi)
  simp only [erase, List.getElem?_map]
  rw [hh, List.getElem?_map, Option.map_map]
  cases block[i]? <;> simp [Instruction.erase]

def pureInstruction {R : ℕ} (i : RAM.Instruction R) : Instruction R := .base (.pure i)

theorem Contains.erase_pure {R : ℕ} {p : Program R} {block : RAM.Program R} {start : ℕ}
    (h : Contains p start (block.map pureInstruction)) : RAM.Contains (RandomRAM.erase (erase p)) start block := by
  have hb : Contains p start ((block.map RandomRAM.Instruction.pure).map Instruction.base) := by
    simpa [List.map_map, pureInstruction, Function.comp_def] using h
  exact hb.erase_base.erase_pure

theorem pure_steps {N R n : ℕ} (G : Input N) [DecidableRel G.Adj] (p : Program R)
    (oracle : Query G → Bool) {s t : RAM.Config R}
    (hs : RAM.Steps (RandomRAM.erase (erase p)) n s t) (tape : ℕ → Fin 2) (offset queries : ℕ) :
    Steps G p oracle tape n ⟨s, offset, queries⟩ ⟨t, offset, queries⟩ :=
  base_steps G p oracle (RandomRAM.pure_steps hs tape offset) queries

end GeneralizedSorting.QueryRAM
