import GeneralizedSorting.QueryCompileExec
import GeneralizedSorting.RandomCompileLabels

namespace GeneralizedSorting.QueryRAM

theorem base_label_bound {R : ℕ} (p : RandomRAM.Program R) (B : ℕ) (hp : p.LabelBound B) :
    Program.LabelBound (p.map Instruction.base) B := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact hp j hj

theorem sourceQueryCode_label_bound {R : ℕ} (u v r c x y : Fin R) (start continuation B : ℕ)
    (hs : start + 20 ≤ B) (hc : continuation ≤ B) :
    (sourceQueryCode u v r c x y start continuation).LabelBound B := by
  intro i hi
  simp only [sourceQueryCode, RAM.unaryRegisterCode, RAM.unaryRegisterLoop, answerCode,
    RAM.clearThree, RAM.compileHeapOp, RAM.assemble, List.map_append, List.map_cons, List.map_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [pureInstruction, Instruction.LabelBound, RandomRAM.Instruction.LabelBound,
    RAM.Instruction.LabelBound]
  all_goals omega

theorem Block.compile_label_bound {R : ℕ} (code : Block R) (c x y : Fin R) (start continuation B : ℕ)
    (hs : start + code.codeSize ≤ B) (hc : continuation ≤ B) :
    (code.compile c x y start continuation).LabelBound B := by
  induction code generalizing start continuation with
  | base code => exact base_label_bound _ B (code.compile_label_bound start continuation B hs hc)
  | ask u v r => exact sourceQueryCode_label_bound u v r c x y start continuation B hs hc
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

def Block.closed {R : ℕ} (code : Block R) (c x y : Fin R) : Program (R + 1) :=
  code.compile c x y 0 code.codeSize ++ [.base (.pure .halt)]

theorem Block.closed_length {R : ℕ} (code : Block R) (c x y : Fin R) : (code.closed c x y).length = code.codeSize + 1 := by
  simp [closed, compile_length]

theorem Block.closed_contains {R : ℕ} (code : Block R) (c x y : Fin R) : Contains (code.closed c x y) 0 (code.compile c x y 0 code.codeSize) := by
  simpa only [List.nil_append, List.length_nil] using contains_prefix [] (code.compile c x y 0 code.codeSize) [.base (.pure .halt)]

theorem Block.closed_label_bound {R : ℕ} (code : Block R) (c x y : Fin R) : (code.closed c x y).LabelBound code.codeSize := by
  intro i hi
  simp only [closed, List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | rfl
  · exact code.compile_label_bound c x y 0 code.codeSize code.codeSize (by omega) le_rfl i hi
  · trivial

theorem Block.closed_halt {R : ℕ} (code : Block R) (c x y : Fin R) : (code.closed c x y)[code.codeSize]? = some (.base (.pure .halt)) := by
  simp [closed, compile_length]

end GeneralizedSorting.QueryRAM
