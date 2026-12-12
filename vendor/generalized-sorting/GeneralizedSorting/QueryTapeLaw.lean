import GeneralizedSorting.QueryProgram
import GeneralizedSorting.BitTapeLaw

namespace GeneralizedSorting

/-- Resolve a fixed oracle for semantic analysis only. This is not a machine
operation and does not replace the charged query implementation. -/
def QueryProgram.resolve {N : ℕ} {G : Input N} {α : Type*}
    (oracle : Query G → Bool) : QueryProgram G α → BitProgram α
  | .ret a => .ret a
  | .flip branch => .flip (fun b => (branch b).resolve oracle)
  | .ask q branch => (branch (oracle q)).resolve oracle

theorem QueryProgram.resolve_run {N : ℕ} {G : Input N} {α : Type*}
    (p : QueryProgram G α) (oracle : Query G → Bool) (tape : ℕ → Fin 2) (offset : ℕ) :
    (p.resolve oracle).run tape offset = ((p.run oracle tape offset).value, (p.run oracle tape offset).nextBit) := by
  induction p generalizing offset with
  | ret a => rfl
  | flip branch ih => exact ih (tape offset) (offset + 1)
  | ask q branch ih => exact ih (oracle q) offset

theorem QueryProgram.resolve_law {N : ℕ} {G : Input N} {α : Type*}
    (p : QueryProgram G α) (oracle : Query G → Bool) : (p.resolve oracle).law = p.law oracle := by
  induction p with
  | ret a => rfl
  | flip branch ih => simp only [resolve, BitProgram.law, law]; simp_rw [ih]
  | ask q branch ih => exact ih (oracle q)

theorem QueryProgram.resolve_bits {N : ℕ} {G : Input N} {α : Type*}
    (p : QueryProgram G α) (oracle : Query G → Bool) : (p.resolve oracle).bitCount ≤ p.bitCount := by
  induction p with
  | ret a => rfl
  | flip branch ih =>
    simp only [resolve, bitCount, BitProgram.bitCount]
    exact Nat.add_le_add_left (max_le_max (ih 0) (ih 1)) 1
  | ask q branch ih =>
    cases hq : oracle q <;> simpa only [resolve, hq, bitCount] using
      (ih _).trans (by first | exact le_max_left _ _ | exact le_max_right _ _)

theorem QueryProgram.fair_tape_law {N : ℕ} {G : Input N} {α : Type*}
    (p : QueryProgram G α) (oracle : Query G → Bool) (B : ℕ) (hB : p.bitCount ≤ B) :
    (fairBits B).map (fun digits => (p.run oracle (tapeOfDigits digits) 0).value) = p.law oracle := by
  simpa only [resolve_run, resolve_law] using
    (p.resolve oracle).fair_tape_law B ((p.resolve_bits oracle).trans hB)

/-- Equality of observable runs on every tape transfers the exact output law.
Observers are specification functions, not free computational instructions. -/
theorem QueryProgram.observed_law_eq {N : ℕ} {G : Input N} {α β γ : Type*}
    (p : QueryProgram G α) (q : QueryProgram G β) (oracle : Query G → Bool)
    (f : α → γ) (g : β → γ)
    (h : ∀ tape, f (p.run oracle tape 0).value = g (q.run oracle tape 0).value) :
    (p.law oracle).map f = (q.law oracle).map g := by
  let B := max p.bitCount q.bitCount
  rw [← p.fair_tape_law oracle B (le_max_left _ _), ← q.fair_tape_law oracle B (le_max_right _ _),
    PMF.map_comp, PMF.map_comp]
  congr 1
  funext digits
  exact h (tapeOfDigits digits)

end GeneralizedSorting
