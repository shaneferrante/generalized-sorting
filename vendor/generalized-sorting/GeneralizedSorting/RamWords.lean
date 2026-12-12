import GeneralizedSorting.RamBounds

namespace GeneralizedSorting.RAM

abbrev Word (w : ℕ) := Fin (2 ^ w)

def wordOfNat (w n : ℕ) : Word w := ⟨n % (2 ^ w), Nat.mod_lt _ (by positivity)⟩

theorem wordOfNat_val (w n : ℕ) (h : n < 2 ^ w) : (wordOfNat w n).val = n := Nat.mod_eq_of_lt h

/-- Finite arrays of bounded words are the RAM's data storage. -/
structure WordState (R w : ℕ) where
  regs : Fin R → Word w
  memory : Bank → Word w → Word w

def Op.wordApply {R w : ℕ} : Op R → WordState R w → WordState R w
  | .zero d, s => { s with regs := Function.update s.regs d (wordOfNat w 0) }
  | .copy d a, s => { s with regs := Function.update s.regs d (s.regs a) }
  | .increment d a, s => { s with regs := Function.update s.regs d (wordOfNat w ((s.regs a).val + 1)) }
  | .load bank d a, s => { s with regs := Function.update s.regs d (s.memory bank (s.regs a)) }
  | .store bank a v, s => { s with memory := Function.update s.memory bank (Function.update (s.memory bank) (s.regs a) (s.regs v)) }

def WordRep {R w : ℕ} (s : State R) (t : WordState R w) : Prop :=
  (∀ i, (t.regs i).val = s.regs i) ∧ ∀ bank a, (t.memory bank a).val = s.memory bank a.val

def Op.Safe {R : ℕ} (w : ℕ) : Op R → State R → Prop
  | .increment _ a, s => s.regs a + 1 < 2 ^ w
  | _, _ => True

theorem Op.safe_of_bound {R : ℕ} (op : Op R) (w B : ℕ) (s : State R)
    (hb : s.Bounded B) (hw : B + 1 < 2 ^ w) : op.Safe w s := by
  cases op <;> try trivial
  exact (Nat.succ_le_succ (hb.1 _)).trans_lt hw

theorem Op.wordApply_rep {R w : ℕ} (op : Op R) (s : State R) (t : WordState R w)
    (hr : WordRep s t) (hs : op.Safe w s) : WordRep (op.apply s) (op.wordApply t) := by
  constructor
  · intro i
    cases op with
    | zero d =>
      by_cases hi : i = d <;> simp [wordApply, apply, hi, wordOfNat, hr.1]
    | copy d a =>
      by_cases hi : i = d <;> simp [wordApply, apply, hi, hr.1]
    | increment d a =>
      by_cases hi : i = d <;> simp [wordApply, apply, hi, hr.1, wordOfNat_val _ _ hs]
    | load bank d a =>
      by_cases hi : i = d <;> simp [wordApply, apply, hi, hr.1, hr.2]
    | store bank a v => exact hr.1 i
  · intro bank address
    cases op with
    | zero d => exact hr.2 bank address
    | copy d a => exact hr.2 bank address
    | increment d a => exact hr.2 bank address
    | load loadBank d a => exact hr.2 bank address
    | store bank' a v =>
      by_cases hb : bank = bank'
      · subst bank'
        by_cases ha : address = t.regs a
        · subst address
          simp [wordApply, apply, hr.1]
        · have hv : address.val ≠ s.regs a := by
            rw [← hr.1 a]
            exact fun hh => ha (Fin.ext hh)
          simp [wordApply, apply, ha, hv, hr.2]
      · simp [wordApply, apply, hb, hr.2]

/-- Encode a naturally represented initial state by reducing every word.
The representation theorem requires actual values to fit. -/
def toWords {R : ℕ} (w : ℕ) (s : State R) : WordState R w where
  regs i := wordOfNat w (s.regs i)
  memory bank a := wordOfNat w (s.memory bank a.val)

theorem toWords_rep {R : ℕ} (w B : ℕ) (s : State R) (hs : s.Bounded B) (hB : B < 2 ^ w) :
    WordRep s (toWords w s) := by
  exact ⟨fun i => wordOfNat_val _ _ ((hs.1 i).trans_lt hB),
    fun bank a => wordOfNat_val _ _ ((hs.2 bank a.val).trans_lt hB)⟩

end GeneralizedSorting.RAM
