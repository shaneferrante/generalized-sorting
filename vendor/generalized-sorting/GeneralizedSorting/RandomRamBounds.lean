import GeneralizedSorting.RandomRamMachine

namespace GeneralizedSorting.RandomRAM

theorem writeBit_bounded {R : ℕ} (r : Fin R) (b : Fin 2) (s : RAM.State R)
    (B : ℕ) (hs : s.Bounded B) : (writeBit r b s).Bounded (B + 1) := by
  constructor
  · intro i
    by_cases hi : i = r
    · simp only [writeBit, hi, Function.update_self]
      have hb := b.isLt
      omega
    · simpa [writeBit, hi] using (hs.1 i).trans (Nat.le_succ B)
  · exact fun bank address => (hs.2 bank address).trans (Nat.le_succ B)

theorem step_bounded {R : ℕ} (p : Program R) (tape : ℕ → Fin 2) (s t : Config R)
    (B : ℕ) (hb : s.1.state.Bounded B) (hs : step p tape s = some t) :
    t.1.state.Bounded (B + 1) := by
  unfold step at hs
  cases hp : p[s.1.pc]? with
  | none => simp [hp] at hs
  | some i =>
    rw [hp] at hs
    cases i with
    | flip r next => cases hs; exact writeBit_bounded _ _ _ _ hb
    | pure i =>
      cases i with
      | halt => cases hs
      | action op next => cases hs; exact op.apply_bounded _ _ hb
      | jump next => cases hs; exact hb.mono (by omega)
      | branchZero r z nz => cases hs; exact hb.mono (by omega)

theorem Steps.bounded {R n : ℕ} {p : Program R} {tape : ℕ → Fin 2} {s t : Config R}
    (hs : Steps p tape n s t) (B : ℕ) (hb : s.1.state.Bounded B) :
    t.1.state.Bounded (B + n) := by
  induction hs generalizing B with
  | zero => simpa using hb
  | succ hstep hrest ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (B + 1) (step_bounded _ _ _ _ B hb hstep)

theorem run_add_of_halt {R : ℕ} (p : Program R) (tape : ℕ → Fin 2) (n extra : ℕ)
    (s t : Config R) (hr : run p tape n s = t) (ht : step p tape t = none) :
    run p tape (n + extra) s = t := by
  induction n generalizing s with
  | zero =>
    simp only [run] at hr
    subst t
    cases extra <;> simp [run, ht]
  | succ n ih =>
    cases hs : step p tape s with
    | none =>
      simp only [run, hs] at hr
      rw [show n + 1 + extra = (n + extra) + 1 by omega, run, hs]
      exact hr
    | some mid =>
      have hn : run p tape n mid = t := by simpa [run, hs] using hr
      simpa [run, hs, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih mid hn

def Instruction.LabelBound {R : ℕ} (B : ℕ) : Instruction R → Prop
  | .pure i => i.LabelBound B
  | .flip _ next => next ≤ B

def Program.LabelBound {R : ℕ} (p : Program R) (B : ℕ) : Prop :=
  ∀ instruction ∈ p, instruction.LabelBound B

end GeneralizedSorting.RandomRAM
