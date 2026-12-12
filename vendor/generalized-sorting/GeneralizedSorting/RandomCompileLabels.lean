import GeneralizedSorting.RandomCompileExec

namespace GeneralizedSorting.RandomRAM

theorem pure_label_bound {R : ℕ} (p : RAM.Program R) (B : ℕ) (hp : p.LabelBound B) :
    Program.LabelBound (p.map Instruction.pure) B := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact hp j hj

theorem Block.compile_label_bound {R : ℕ} (code : Block R) (start continuation B : ℕ)
    (hs : start + code.codeSize ≤ B) (hc : continuation ≤ B) :
    (code.compile start continuation).LabelBound B := by
  induction code generalizing start continuation with
  | pure code => exact pure_label_bound _ B (RAM.compile_label_bound code start continuation B hs hc)
  | coin r =>
    intro i hi
    simp only [compile, coinCode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    dsimp only [codeSize] at hs
    rcases hi with (rfl | rfl | rfl) | hi
    · change start + 1 ≤ B; omega
    · exact ⟨hc, by omega⟩
    · change start + 3 ≤ B; omega
    · exact pure_label_bound _ B (RAM.assemble_label_bound _ (start + 3) continuation B
        (by change start + 3 + 4 ≤ B; omega) hc) i hi
  | seq a b iha ihb =>
    intro i hi
    simp only [compile, List.mem_append] at hi
    dsimp only [codeSize] at hs
    rcases hi with hi | hi
    · exact iha start (start + a.codeSize) (by omega) (by omega) i hi
    · exact ihb (start + a.codeSize) continuation (by omega) hc i hi
  | branch r a b iha ihb =>
    intro i hi
    simp only [compile, List.mem_cons, List.mem_append] at hi
    dsimp only [codeSize] at hs
    rcases hi with rfl | hi | hi
    · exact ⟨by omega, by omega⟩
    · exact iha (start + 1) continuation (by omega) hc i hi
    · exact ihb (start + 1 + a.codeSize) continuation (by omega) hc i hi
  | loop r body ih =>
    intro i hi
    simp only [compile, List.mem_cons] at hi
    dsimp only [codeSize] at hs
    rcases hi with rfl | hi
    · exact ⟨hc, by omega⟩
    · exact ih (start + 1) start (by omega) (by omega) i hi

def Block.closed {R : ℕ} (code : Block R) : Program (R + 1) :=
  code.compile 0 code.codeSize ++ [.pure .halt]

theorem Block.closed_length {R : ℕ} (code : Block R) : code.closed.length = code.codeSize + 1 := by
  simp [closed, compile_length]

theorem Block.closed_contains {R : ℕ} (code : Block R) : Contains code.closed 0 (code.compile 0 code.codeSize) := by
  simpa only [List.nil_append, List.length_nil] using contains_prefix [] (code.compile 0 code.codeSize) [.pure .halt]

theorem Block.closed_label_bound {R : ℕ} (code : Block R) : code.closed.LabelBound code.codeSize := by
  intro i hi
  simp only [closed, List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | rfl
  · exact code.compile_label_bound 0 code.codeSize code.codeSize (by omega) le_rfl i hi
  · trivial

theorem Block.closed_halt {R : ℕ} (code : Block R) : code.closed[code.codeSize]? = some (.pure .halt) := by
  simp [closed, compile_length]

end GeneralizedSorting.RandomRAM
