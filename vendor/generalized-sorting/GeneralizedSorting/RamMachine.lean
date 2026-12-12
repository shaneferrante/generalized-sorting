import GeneralizedSorting.MachineHeapBounds

/-! RAM-001: fixed primitive word operations. Natural-valued semantics is an
intermediate specification; bounded-word refinement must justify absence of
overflow. Memory functions denote arrays, and are never runtime instructions. -/

namespace GeneralizedSorting.RAM

inductive Bank where
  | left | right
  deriving DecidableEq, Repr

structure State (R : ℕ) where
  regs : Fin R → ℕ
  memory : Bank → ℕ → ℕ

inductive Op (R : ℕ) where
  | zero : Fin R → Op R
  | copy : Fin R → Fin R → Op R
  | increment : Fin R → Fin R → Op R
  | load : Bank → Fin R → Fin R → Op R
  | store : Bank → Fin R → Fin R → Op R
  deriving DecidableEq, Repr

def Op.apply {R : ℕ} : Op R → State R → State R
  | .zero d, s => { s with regs := Function.update s.regs d 0 }
  | .copy d a, s => { s with regs := Function.update s.regs d (s.regs a) }
  | .increment d a, s => { s with regs := Function.update s.regs d (s.regs a + 1) }
  | .load bank d a, s => { s with regs := Function.update s.regs d (s.memory bank (s.regs a)) }
  | .store bank a v, s => { s with memory := Function.update s.memory bank (Function.update (s.memory bank) (s.regs a) (s.regs v)) }

/-- A flat immutable instruction array. Every code address is explicit. -/
inductive Instruction (R : ℕ) where
  | action : Op R → ℕ → Instruction R
  | jump : ℕ → Instruction R
  | branchZero : Fin R → ℕ → ℕ → Instruction R
  | halt : Instruction R
  deriving DecidableEq, Repr

abbrev Program (R : ℕ) := List (Instruction R)

structure Config (R : ℕ) where
  pc : ℕ
  state : State R

def step {R : ℕ} (program : Program R) (s : Config R) : Option (Config R) :=
  match program[s.pc]? with
  | none | some .halt => none
  | some (.action op next) => some ⟨next, op.apply s.state⟩
  | some (.jump next) => some ⟨next, s.state⟩
  | some (.branchZero r z nz) => some ⟨if s.state.regs r = 0 then z else nz, s.state⟩

def run {R : ℕ} (program : Program R) : ℕ → Config R → Config R
  | 0, s => s
  | fuel + 1, s => match step program s with
      | none => s
      | some t => run program fuel t

inductive Steps {R : ℕ} (program : Program R) : ℕ → Config R → Config R → Prop
  | zero (s) : Steps program 0 s s
  | succ {n s t u} : step program s = some t → Steps program n t u → Steps program (n + 1) s u

theorem Steps.trans {R : ℕ} {p : Program R} {a b : ℕ} {s t u : Config R}
    (h1 : Steps p a s t) (h2 : Steps p b t u) : Steps p (a + b) s u := by
  induction h1 with
  | zero => simpa using h2
  | succ hs ht ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Steps.succ hs (ih h2)

theorem Steps.run {R n : ℕ} {p : Program R} {s t : Config R} (h : Steps p n s t) : run p n s = t := by
  induction h with
  | zero => rfl
  | succ hs ht ih => simpa [RAM.run, hs] using ih

/-- Straight-line opcode execution, separate from the flat instruction addresses. -/
def execute {R : ℕ} : List (Op R) → State R → State R
  | [], s => s
  | op :: rest, s => execute rest (op.apply s)

theorem execute_append {R : ℕ} (a b : List (Op R)) (s : State R) :
    execute (a ++ b) s = execute b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih (op.apply s)

/-- Assemble a straight-line block with explicit successor labels. -/
def assemble {R : ℕ} : List (Op R) → ℕ → ℕ → Program R
  | [], _, _ => []
  | [op], _, continuation => [.action op continuation]
  | op :: next :: rest, start, continuation =>
      .action op (start + 1) :: assemble (next :: rest) (start + 1) continuation

theorem assemble_length {R : ℕ} (ops : List (Op R)) (start continuation : ℕ) :
    (assemble ops start continuation).length = ops.length := by
  induction ops using List.twoStepInduction generalizing start with
  | nil => rfl
  | singleton op => rfl
  | cons_cons op next rest ih0 ih1 => simp only [assemble, List.length_cons, ih1]

end GeneralizedSorting.RAM
