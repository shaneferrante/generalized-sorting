import GeneralizedSorting.RamWords
import GeneralizedSorting.RamLabels

namespace GeneralizedSorting.RAM

inductive WordInstruction (R w : ℕ) where
  | action : Op R → Word w → WordInstruction R w
  | jump : Word w → WordInstruction R w
  | branchZero : Fin R → Word w → Word w → WordInstruction R w
  | halt : WordInstruction R w
  deriving DecidableEq, Repr

def Instruction.toWords {R : ℕ} (w : ℕ) : Instruction R → WordInstruction R w
  | .action op next => .action op (wordOfNat w next)
  | .jump next => .jump (wordOfNat w next)
  | .branchZero r z nz => .branchZero r (wordOfNat w z) (wordOfNat w nz)
  | .halt => .halt

abbrev WordProgram (R w : ℕ) := List (WordInstruction R w)

structure WordConfig (R w : ℕ) where
  pc : Word w
  state : WordState R w

def WordConfigRep {R w : ℕ} (s : Config R) (t : WordConfig R w) : Prop :=
  t.pc.val = s.pc ∧ WordRep s.state t.state

def wordStep {R w : ℕ} (p : WordProgram R w) (s : WordConfig R w) : Option (WordConfig R w) :=
  match p[s.pc.val]? with
  | none | some .halt => none
  | some (.action op next) => some ⟨next, op.wordApply s.state⟩
  | some (.jump next) => some ⟨next, s.state⟩
  | some (.branchZero r z nz) => some ⟨if (s.state.regs r).val = 0 then z else nz, s.state⟩

def wordRun {R w : ℕ} (p : WordProgram R w) : ℕ → WordConfig R w → WordConfig R w
  | 0, s => s
  | fuel + 1, s => match wordStep p s with
      | none => s
      | some t => wordRun p fuel t

inductive WordSteps {R w : ℕ} (p : WordProgram R w) : ℕ → WordConfig R w → WordConfig R w → Prop
  | zero (s) : WordSteps p 0 s s
  | succ {n s t u} : wordStep p s = some t → WordSteps p n t u → WordSteps p (n + 1) s u

theorem WordSteps.run {R w n : ℕ} {p : WordProgram R w} {s t : WordConfig R w}
    (h : WordSteps p n s t) : wordRun p n s = t := by
  induction h with
  | zero => rfl
  | succ hs ht ih => simpa [wordRun, hs] using ih

theorem wordStep_simulation {R w B L : ℕ} (p : Program R) (s t : Config R) (sw : WordConfig R w)
    (hp : p.LabelBound L) (hL : L < 2 ^ w) (hb : s.state.Bounded B) (hB : B + 1 < 2 ^ w)
    (hr : WordConfigRep s sw) (hs : step p s = some t) :
    ∃ tw, wordStep (p.map (Instruction.toWords w)) sw = some tw ∧ WordConfigRep t tw := by
  have hfetch : (p.map (Instruction.toWords w))[sw.pc.val]? = (p[s.pc]?).map (Instruction.toWords w) := by
    rw [List.getElem?_map, hr.1]
  unfold step at hs
  cases hpc : p[s.pc]? with
  | none => simp [hpc] at hs
  | some instruction =>
    rw [hpc] at hs
    have hlabel := hp instruction (List.mem_of_getElem? hpc)
    cases instruction with
    | halt => cases hs
    | action op next =>
      cases hs
      refine ⟨⟨wordOfNat w next, op.wordApply sw.state⟩, ?_, ?_⟩
      · simp [wordStep, hfetch, hpc, Instruction.toWords]
      · exact ⟨wordOfNat_val _ _ (hlabel.trans_lt hL), op.wordApply_rep _ _ hr.2 (op.safe_of_bound w B _ hb hB)⟩
    | jump next =>
      cases hs
      refine ⟨⟨wordOfNat w next, sw.state⟩, ?_, ?_⟩
      · simp [wordStep, hfetch, hpc, Instruction.toWords]
      · exact ⟨wordOfNat_val _ _ (hlabel.trans_lt hL), hr.2⟩
    | branchZero r z nz =>
      cases hs
      by_cases hz : s.state.regs r = 0
      · refine ⟨⟨wordOfNat w z, sw.state⟩, ?_, ?_⟩
        · simp [wordStep, hfetch, hpc, Instruction.toWords, hr.2.1 r, hz]
        · exact ⟨by simpa [hz] using wordOfNat_val w z (hlabel.1.trans_lt hL), hr.2⟩
      · refine ⟨⟨wordOfNat w nz, sw.state⟩, ?_, ?_⟩
        · simp [wordStep, hfetch, hpc, Instruction.toWords, hr.2.1 r, hz]
        · exact ⟨by simpa [hz] using wordOfNat_val w nz (hlabel.2.trans_lt hL), hr.2⟩

theorem Steps.words {R w n B L : ℕ} {p : Program R} {s t : Config R}
    (hs : Steps p n s t) (hp : p.LabelBound L) (hL : L < 2 ^ w)
    (hb : s.state.Bounded B) (hB : B + n < 2 ^ w)
    (sw : WordConfig R w) (hr : WordConfigRep s sw) :
    ∃ tw, WordSteps (p.map (Instruction.toWords w)) n sw tw ∧ WordConfigRep t tw := by
  induction hs generalizing B sw with
  | zero => exact ⟨sw, WordSteps.zero _, hr⟩
  | @succ n s mid t hstep hrest ih =>
    obtain ⟨mw, hm, hmr⟩ := wordStep_simulation p s mid sw hp hL hb (by omega) hr hstep
    have hmb := step_bounded p s mid B hb hstep
    obtain ⟨tw, ht, htr⟩ := ih hmb (by omega : B + 1 + n < 2 ^ w) mw hmr
    exact ⟨tw, WordSteps.succ hm ht, htr⟩

end GeneralizedSorting.RAM
