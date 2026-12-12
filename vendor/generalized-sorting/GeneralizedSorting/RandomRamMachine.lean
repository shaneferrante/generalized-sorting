import GeneralizedSorting.RamWordExecution
import GeneralizedSorting.BitTapeLaw

/-! RAND-RAM-001 adds a single fair-bit instruction to RAM-001. The tape and
its offset specify environmental coin outcomes; they are not runtime oracles
for arbitrary functions. Every successful step, including `flip`, costs one.
`program` below is a probability specification, not an instruction. -/

namespace GeneralizedSorting.RandomRAM

inductive Instruction (R : ℕ) where
  | pure : RAM.Instruction R → Instruction R
  | flip : Fin R → ℕ → Instruction R
  deriving DecidableEq, Repr

abbrev Program (R : ℕ) := List (Instruction R)
abbrev Config (R : ℕ) := RAM.Config R × ℕ

def writeBit {R : ℕ} (r : Fin R) (b : Fin 2) (s : RAM.State R) : RAM.State R :=
  { s with regs := Function.update s.regs r b.val }

def pureNext {R : ℕ} (i : RAM.Instruction R) (s : RAM.State R) : Option (RAM.Config R) :=
  match i with
  | .halt => none
  | .action op next => some ⟨next, op.apply s⟩
  | .jump next => some ⟨next, s⟩
  | .branchZero r z nz => some ⟨if s.regs r = 0 then z else nz, s⟩

def step {R : ℕ} (p : Program R) (tape : ℕ → Fin 2) (s : Config R) : Option (Config R) :=
  match p[s.1.pc]? with
  | none => none
  | some (.pure i) => (pureNext i s.1.state).map (fun t => (t, s.2))
  | some (.flip r next) => some (⟨next, writeBit r (tape s.2) s.1.state⟩, s.2 + 1)

def run {R : ℕ} (p : Program R) (tape : ℕ → Fin 2) : ℕ → Config R → Config R
  | 0, s => s
  | fuel + 1, s => match step p tape s with
      | none => s
      | some t => run p tape fuel t

inductive Steps {R : ℕ} (p : Program R) (tape : ℕ → Fin 2) : ℕ → Config R → Config R → Prop
  | zero (s) : Steps p tape 0 s s
  | succ {n s t u} : step p tape s = some t → Steps p tape n t u → Steps p tape (n + 1) s u

theorem Steps.trans {R : ℕ} {p : Program R} {tape : ℕ → Fin 2} {a b : ℕ} {s t u : Config R}
    (h1 : Steps p tape a s t) (h2 : Steps p tape b t u) : Steps p tape (a + b) s u := by
  induction h1 with
  | zero => simpa using h2
  | succ hs ht ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Steps.succ hs (ih h2)

theorem Steps.run {R n : ℕ} {p : Program R} {tape : ℕ → Fin 2} {s t : Config R}
    (h : Steps p tape n s t) : run p tape n s = t := by
  induction h with
  | zero => rfl
  | succ hs ht ih => simpa [RandomRAM.run, hs] using ih

/-- A pure projection stops at flips. A projected execution therefore cannot
silently execute or discard a random instruction. -/
def Instruction.erase {R : ℕ} : Instruction R → RAM.Instruction R
  | .pure i => i
  | .flip _ _ => .halt

def erase {R : ℕ} (p : Program R) : RAM.Program R := p.map Instruction.erase

theorem pure_step {R : ℕ} (p : Program R) (tape : ℕ → Fin 2) (s t : RAM.Config R)
    (offset : ℕ) (hs : RAM.step (erase p) s = some t) :
    step p tape (s, offset) = some (t, offset) := by
  unfold RAM.step erase at hs
  rw [List.getElem?_map] at hs
  cases hp : p[s.pc]? with
  | none => simp [hp] at hs
  | some i =>
    cases i with
    | flip r next => simp [hp, Instruction.erase] at hs
    | pure i =>
      cases i <;> simp_all [Instruction.erase, step, pureNext]

theorem pure_steps {R n : ℕ} {p : Program R} {s t : RAM.Config R}
    (hs : RAM.Steps (erase p) n s t) (tape : ℕ → Fin 2) (offset : ℕ) :
    Steps p tape n (s, offset) (t, offset) := by
  induction hs with
  | zero => exact Steps.zero _
  | succ hs ht ih => exact Steps.succ (pure_step p tape _ _ offset hs) ih

/-- Sequential independent coins, with exactly the same instruction fuel and
early-halting behavior as the operational machine. -/
def program {R : ℕ} (p : Program R) : ℕ → RAM.Config R → BitProgram (RAM.Config R)
  | 0, s => .ret s
  | fuel + 1, s => match p[s.pc]? with
      | none => .ret s
      | some (.pure i) => match pureNext i s.state with
          | none => .ret s
          | some t => program p fuel t
      | some (.flip r next) => .flip (fun b => program p fuel ⟨next, writeBit r b s.state⟩)

theorem program_run {R : ℕ} (p : Program R) (fuel : ℕ) (tape : ℕ → Fin 2)
    (s : RAM.Config R) (offset : ℕ) :
    (program p fuel s).run tape offset = run p tape fuel (s, offset) := by
  induction fuel generalizing s offset with
  | zero => rfl
  | succ fuel ih =>
    cases hp : p[s.pc]? with
    | none => simp [program, run, step, hp, BitProgram.run]
    | some i =>
      cases i with
      | flip r next => simp [program, run, step, hp, BitProgram.run, ih]
      | pure i =>
        cases hn : pureNext i s.state <;> simp [program, run, step, hp, hn, BitProgram.run, ih]

theorem program_bits {R : ℕ} (p : Program R) (fuel : ℕ) (s : RAM.Config R) :
    (program p fuel s).bitCount ≤ fuel := by
  induction fuel generalizing s with
  | zero => simp [program, BitProgram.bitCount]
  | succ fuel ih =>
    cases hp : p[s.pc]? with
    | none => simp [program, hp, BitProgram.bitCount]
    | some i =>
      cases i with
      | flip r next =>
        simp only [program, hp, BitProgram.bitCount]
        have h0 := ih (⟨next, writeBit r 0 s.state⟩ : RAM.Config R)
        have h1 := ih (⟨next, writeBit r 1 s.state⟩ : RAM.Config R)
        omega
      | pure i =>
        cases hn : pureNext i s.state with
        | none => simp [program, hp, hn, BitProgram.bitCount]
        | some t => simpa only [program, hp, hn] using (ih t).trans (Nat.le_succ fuel)

theorem fair_run_law {R : ℕ} (p : Program R) (fuel : ℕ) (s : RAM.Config R) :
    (fairBits fuel).map (fun digits => (run p (tapeOfDigits digits) fuel (s, 0)).1) =
      (program p fuel s).law := by
  simpa only [program_run] using (program p fuel s).fair_tape_law fuel (program_bits p fuel s)

end GeneralizedSorting.RandomRAM
