import GeneralizedSorting.BitProgramRun

namespace GeneralizedSorting

def tapeOfDigits {B : ℕ} (digits : Fin B → Fin 2) : ℕ → Fin 2 :=
  fun i => if h : i < B then digits ⟨i, h⟩ else 0

theorem tapeOfDigits_at {B : ℕ} (digits : Fin B → Fin 2) (i : Fin B) :
    tapeOfDigits digits i.val = digits i := by simp [tapeOfDigits, i.isLt]

theorem tapeOfDigits_cons_zero {B : ℕ} (b : Fin 2) (digits : Fin B → Fin 2) :
    tapeOfDigits (Fin.cons b digits) 0 = b := by simp [tapeOfDigits]

theorem tapeOfDigits_cons_succ {B : ℕ} (b : Fin 2) (digits : Fin B → Fin 2) (i : ℕ) :
    tapeOfDigits (Fin.cons b digits) (i + 1) = tapeOfDigits digits i := by
  by_cases hi : i < B
  · have hi' : i + 1 < B + 1 := by omega
    simp only [tapeOfDigits, dif_pos hi, dif_pos hi']
    change (Fin.cons b digits : Fin (B + 1) → Fin 2) (Fin.succ (⟨i, hi⟩ : Fin B)) = digits ⟨i, hi⟩
    exact Fin.cons_succ (α := fun _ : Fin (B + 1) => Fin 2) b digits ⟨i, hi⟩
  · have hi' : ¬ i + 1 < B + 1 := by omega
    simp [tapeOfDigits, hi, hi']

theorem BitProgram.branch_bits_le {α : Type*} (branch : Fin 2 → BitProgram α) (b : Fin 2) :
    (branch b).bitCount ≤ max (branch 0).bitCount (branch 1).bitCount := by
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem BitProgram.run_congr_prefix {α : Type*} (p : BitProgram α)
    (a b : ℕ → Fin 2) (offset : ℕ)
    (h : ∀ i, offset ≤ i → i < offset + p.bitCount → a i = b i) :
    p.run a offset = p.run b offset := by
  induction p generalizing offset with
  | ret value => rfl
  | flip branch ih =>
    have hhead : a offset = b offset := h offset le_rfl (by simp [bitCount])
    simp only [run, hhead]
    apply ih (b offset) (offset + 1)
    intro i hlo hhi
    have hb := branch_bits_le branch (b offset)
    apply h i (by omega)
    simp only [bitCount]
    omega

theorem BitProgram.run_congr_of_budget {α : Type*} (p : BitProgram α)
    (a b : ℕ → Fin 2) (offset B : ℕ) (hB : p.bitCount ≤ B)
    (h : ∀ i, offset ≤ i → i < offset + B → a i = b i) :
    p.run a offset = p.run b offset := by
  apply p.run_congr_prefix a b offset
  intro i hlo hhi
  exact h i hlo (by omega)

theorem BitProgram.run_shift {α : Type*} (p : BitProgram α) (tape : ℕ → Fin 2) (k offset : ℕ) :
    p.run (fun i => tape (k + i)) offset =
      ((p.run tape (k + offset)).1, (p.run tape (k + offset)).2 - k) := by
  induction p generalizing offset with
  | ret value => simp [run]
  | flip branch ih =>
    simpa only [run, Nat.add_assoc] using ih (tape (k + offset)) (offset + 1)

theorem BitProgram.run_cons_tail {α : Type*} (p : BitProgram α) {B : ℕ}
    (b : Fin 2) (digits : Fin B → Fin 2) :
    (p.run (tapeOfDigits (Fin.cons b digits)) 1).1 = (p.run (tapeOfDigits digits) 0).1 := by
  have he : (fun i => tapeOfDigits (Fin.cons b digits) (1 + i)) = tapeOfDigits digits := by
    funext i
    simpa only [Nat.add_comm] using tapeOfDigits_cons_succ b digits i
  have hh := congrArg Prod.fst (p.run_shift (tapeOfDigits (Fin.cons b digits)) 1 0)
  simpa only [he, Nat.add_zero] using hh.symm

theorem BitProgram.flip_run_digits {α : Type*} (branch : Fin 2 → BitProgram α) {B : ℕ}
    (b : Fin 2) (digits : Fin B → Fin 2) :
    ((BitProgram.flip branch).run (tapeOfDigits (Fin.cons b digits)) 0).1 =
      ((branch b).run (tapeOfDigits digits) 0).1 := by
  simp only [run, tapeOfDigits_cons_zero]
  exact (branch b).run_cons_tail b digits

end GeneralizedSorting
