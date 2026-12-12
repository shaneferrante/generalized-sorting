import GeneralizedSorting.RamCompile

namespace GeneralizedSorting.RAM

def Instruction.LabelBound {R : ℕ} (B : ℕ) : Instruction R → Prop
  | .action _ next | .jump next => next ≤ B
  | .branchZero _ z nz => z ≤ B ∧ nz ≤ B
  | .halt => True

def Program.LabelBound {R : ℕ} (p : Program R) (B : ℕ) : Prop :=
  ∀ instruction ∈ p, instruction.LabelBound B

theorem assemble_label_bound {R : ℕ} (ops : List (Op R)) (start continuation B : ℕ)
    (hs : start + ops.length ≤ B) (hc : continuation ≤ B) :
    (assemble ops start continuation).LabelBound B := by
  induction ops using List.twoStepInduction generalizing start with
  | nil => intro i hi; simp [assemble] at hi
  | singleton op =>
    intro i hi
    simp only [assemble, List.mem_singleton] at hi
    subst i
    exact hc
  | cons_cons op next rest ih0 ih1 =>
    intro i hi
    simp only [assemble, List.mem_cons] at hi
    rcases hi with rfl | hi
    · change start + 1 ≤ B
      simp only [List.length_cons] at hs
      omega
    · exact ih1 next (start + 1) (by simp only [List.length_cons] at *; omega) i hi

theorem compile_label_bound {R : ℕ} (code : Machine.Code R) (start continuation B : ℕ)
    (hs : start + codeSize code ≤ B) (hc : continuation ≤ B) :
    (compile code start continuation).LabelBound B := by
  induction code generalizing start continuation with
  | skip =>
    intro i hi
    simp only [compile, List.mem_singleton] at hi
    subst i
    exact hc
  | op instruction => exact assemble_label_bound _ _ _ B hs hc
  | seq a b iha ihb =>
    intro i hi
    simp only [compile, List.mem_append] at hi
    dsimp [codeSize] at hs
    rcases hi with hi | hi
    · exact iha start (start + codeSize a) (by omega) (by omega) i hi
    · exact ihb (start + codeSize a) continuation (by omega) hc i hi
  | branch r a b iha ihb =>
    intro i hi
    simp only [compile, List.mem_cons, List.mem_append] at hi
    dsimp [codeSize] at hs
    rcases hi with rfl | hi | hi
    · exact ⟨by omega, by omega⟩
    · exact iha (start + 1) continuation (by omega) hc i hi
    · exact ihb (start + 1 + codeSize a) continuation (by omega) hc i hi
  | loop r body ih =>
    intro i hi
    simp only [compile, List.mem_cons] at hi
    dsimp [codeSize] at hs
    rcases hi with rfl | hi
    · exact ⟨hc, by omega⟩
    · exact ih (start + 1) start (by omega) (by omega) i hi

def closedProgram {R : ℕ} (code : Machine.Code R) : Program (R + 1) :=
  compile code 0 (codeSize code) ++ [.halt]

theorem closedProgram_length {R : ℕ} (code : Machine.Code R) :
    (closedProgram code).length = codeSize code + 1 := by simp [closedProgram, compile_length]

theorem closedProgram_contains {R : ℕ} (code : Machine.Code R) :
    Contains (closedProgram code) 0 (compile code 0 (codeSize code)) := by
  simpa only [List.nil_append, List.length_nil] using contains_prefix [] (compile code 0 (codeSize code)) [.halt]

theorem closedProgram_label_bound {R : ℕ} (code : Machine.Code R) :
    (closedProgram code).LabelBound (codeSize code) := by
  intro i hi
  simp only [closedProgram, List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | rfl
  · exact compile_label_bound code 0 (codeSize code) (codeSize code) (by omega) le_rfl i hi
  · trivial

theorem closedProgram_halt {R : ℕ} (code : Machine.Code R) :
    (closedProgram code)[codeSize code]? = some .halt := by
  simp [closedProgram, compile_length]

end GeneralizedSorting.RAM
