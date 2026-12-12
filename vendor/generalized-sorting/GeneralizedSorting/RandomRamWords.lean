import GeneralizedSorting.RandomRamBounds

namespace GeneralizedSorting.RandomRAM

inductive WordInstruction (R w : ℕ) where
  | pure : RAM.WordInstruction R w → WordInstruction R w
  | flip : Fin R → RAM.Word w → WordInstruction R w
  deriving DecidableEq, Repr

def Instruction.toWords {R : ℕ} (w : ℕ) : Instruction R → WordInstruction R w
  | .pure i => .pure (i.toWords w)
  | .flip r next => .flip r (RAM.wordOfNat w next)

abbrev WordProgram (R w : ℕ) := List (WordInstruction R w)
abbrev WordConfig (R w : ℕ) := RAM.WordConfig R w × ℕ

def wordWriteBit {R w : ℕ} (r : Fin R) (b : Fin 2) (s : RAM.WordState R w) : RAM.WordState R w :=
  { s with regs := Function.update s.regs r (RAM.wordOfNat w b.val) }

def wordPureNext {R w : ℕ} (i : RAM.WordInstruction R w) (s : RAM.WordState R w) :
    Option (RAM.WordConfig R w) :=
  match i with
  | .halt => none
  | .action op next => some ⟨next, op.wordApply s⟩
  | .jump next => some ⟨next, s⟩
  | .branchZero r z nz => some ⟨if (s.regs r).val = 0 then z else nz, s⟩

def wordStep {R w : ℕ} (p : WordProgram R w) (tape : ℕ → Fin 2) (s : WordConfig R w) :
    Option (WordConfig R w) :=
  match p[s.1.pc.val]? with
  | none => none
  | some (.pure i) => (wordPureNext i s.1.state).map (fun t => (t, s.2))
  | some (.flip r next) => some (⟨next, wordWriteBit r (tape s.2) s.1.state⟩, s.2 + 1)

def wordRun {R w : ℕ} (p : WordProgram R w) (tape : ℕ → Fin 2) : ℕ → WordConfig R w → WordConfig R w
  | 0, s => s
  | fuel + 1, s => match wordStep p tape s with
      | none => s
      | some t => wordRun p tape fuel t

def WordConfigRep {R w : ℕ} (s : Config R) (t : WordConfig R w) : Prop :=
  RAM.WordConfigRep s.1 t.1 ∧ t.2 = s.2

theorem wordWriteBit_rep {R w : ℕ} (r : Fin R) (b : Fin 2)
    (s : RAM.State R) (t : RAM.WordState R w) (hr : RAM.WordRep s t) (hw : 1 < 2 ^ w) :
    RAM.WordRep (writeBit r b s) (wordWriteBit r b t) := by
  constructor
  · intro i
    by_cases hi : i = r
    · have hb : b.val < 2 ^ w := by have := b.isLt; omega
      simp [writeBit, wordWriteBit, hi, RAM.wordOfNat_val _ _ hb]
    · simpa [writeBit, wordWriteBit, hi] using hr.1 i
  · exact hr.2

theorem wordPureNext_rep {R w B L : ℕ} (i : RAM.Instruction R)
    (s : RAM.State R) (t : RAM.Config R) (sw : RAM.WordState R w)
    (hl : i.LabelBound L) (hL : L < 2 ^ w) (hb : s.Bounded B) (hB : B + 1 < 2 ^ w)
    (hr : RAM.WordRep s sw) (hs : pureNext i s = some t) :
    ∃ tw, wordPureNext (i.toWords w) sw = some tw ∧ RAM.WordConfigRep t tw := by
  have hs' : RAM.step [i] ⟨0, s⟩ = some t := by
    cases i with
    | halt => simp [pureNext] at hs
    | action op next => simpa [RAM.step, pureNext] using hs
    | jump next => simpa [RAM.step, pureNext] using hs
    | branchZero r z nz => simpa [RAM.step, pureNext] using hs
  have hl' : RAM.Program.LabelBound [i] L := by
    intro j hj
    have he : j = i := List.mem_singleton.mp hj
    exact he ▸ hl
  obtain ⟨tw, ht, htr⟩ := RAM.wordStep_simulation [i] ⟨0, s⟩ t
    ⟨RAM.wordOfNat w 0, sw⟩ hl' hL hb hB ⟨by simp [RAM.wordOfNat], hr⟩ hs'
  refine ⟨tw, ?_, htr⟩
  cases i with
  | halt => simp [RAM.wordStep, RAM.wordOfNat, RAM.Instruction.toWords] at ht
  | action op next => simpa [RAM.wordStep, RAM.wordOfNat, RAM.Instruction.toWords, wordPureNext] using ht
  | jump next => simpa [RAM.wordStep, RAM.wordOfNat, RAM.Instruction.toWords, wordPureNext] using ht
  | branchZero r z nz => simpa [RAM.wordStep, RAM.wordOfNat, RAM.Instruction.toWords, wordPureNext] using ht

theorem wordStep_simulation {R w B L : ℕ} (p : Program R) (tape : ℕ → Fin 2)
    (s t : Config R) (sw : WordConfig R w) (hp : p.LabelBound L) (hL : L < 2 ^ w)
    (hb : s.1.state.Bounded B) (hB : B + 1 < 2 ^ w)
    (hr : WordConfigRep s sw) (hs : step p tape s = some t) :
    ∃ tw, wordStep (p.map (Instruction.toWords w)) tape sw = some tw ∧ WordConfigRep t tw := by
  have hfetch : (p.map (Instruction.toWords w))[sw.1.pc.val]? =
      (p[s.1.pc]?).map (Instruction.toWords w) := by rw [List.getElem?_map, hr.1.1]
  unfold step at hs
  cases hpc : p[s.1.pc]? with
  | none => simp [hpc] at hs
  | some i =>
    rw [hpc] at hs
    have hl := hp i (List.mem_of_getElem? hpc)
    cases i with
    | flip r next =>
      cases hs
      refine ⟨(⟨RAM.wordOfNat w next, wordWriteBit r (tape s.2) sw.1.state⟩, s.2 + 1), ?_, ?_⟩
      · simp [wordStep, hfetch, hpc, Instruction.toWords, hr.2]
      · exact ⟨⟨RAM.wordOfNat_val _ _ (hl.trans_lt hL), wordWriteBit_rep _ _ _ _ hr.1.2 (by omega)⟩, rfl⟩
    | pure i =>
      cases hn : pureNext i s.1.state with
      | none => simp [hn] at hs
      | some mid =>
        simp only [hn, Option.map_some, Option.some.injEq] at hs
        subst t
        obtain ⟨mw, hm, hmr⟩ := wordPureNext_rep i s.1.state mid sw.1.state hl hL hb hB hr.1.2 hn
        refine ⟨(mw, s.2), ?_, hmr, rfl⟩
        simp [wordStep, hfetch, hpc, Instruction.toWords, hm, hr.2]

inductive WordSteps {R w : ℕ} (p : WordProgram R w) (tape : ℕ → Fin 2) :
    ℕ → WordConfig R w → WordConfig R w → Prop
  | zero (s) : WordSteps p tape 0 s s
  | succ {n s t u} : wordStep p tape s = some t → WordSteps p tape n t u → WordSteps p tape (n + 1) s u

theorem WordSteps.run {R w n : ℕ} {p : WordProgram R w} {tape : ℕ → Fin 2} {s t : WordConfig R w}
    (hs : WordSteps p tape n s t) : wordRun p tape n s = t := by
  induction hs with
  | zero => rfl
  | succ hs ht ih => simpa [wordRun, hs] using ih

theorem Steps.words {R w n B L : ℕ} {p : Program R} {tape : ℕ → Fin 2} {s t : Config R}
    (hs : Steps p tape n s t) (hp : p.LabelBound L) (hL : L < 2 ^ w)
    (hb : s.1.state.Bounded B) (hB : B + n < 2 ^ w)
    (sw : WordConfig R w) (hr : WordConfigRep s sw) :
    ∃ tw, WordSteps (p.map (Instruction.toWords w)) tape n sw tw ∧ WordConfigRep t tw := by
  induction hs generalizing B sw with
  | zero => exact ⟨sw, WordSteps.zero _, hr⟩
  | @succ n s mid t hstep hrest ih =>
    obtain ⟨mw, hm, hmr⟩ := wordStep_simulation p tape s mid sw hp hL hb (by omega) hr hstep
    obtain ⟨tw, ht, htr⟩ := ih (step_bounded _ _ _ _ B hb hstep)
      (by omega : B + 1 + n < 2 ^ w) mw hmr
    exact ⟨tw, WordSteps.succ hm ht, htr⟩

end GeneralizedSorting.RandomRAM
