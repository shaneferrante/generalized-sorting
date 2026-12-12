import GeneralizedSorting.BitProgramRun
import GeneralizedSorting.SamplerProgram

namespace GeneralizedSorting

theorem BitProgram.bind_ret {α : Type*} (p : BitProgram α) : p.bind .ret = p := by
  induction p with
  | ret a => rfl
  | flip branch ih =>
    simp only [bind]
    congr
    funext b
    exact ih b

theorem BitProgram.bind_assoc {α β γ : Type*} (p : BitProgram α) (f : α → BitProgram β)
    (g : β → BitProgram γ) : (p.bind f).bind g = p.bind (fun a => (f a).bind g) := by
  induction p with
  | ret a => rfl
  | flip branch ih =>
    simp only [bind]
    congr
    funext b
    exact ih b

theorem extensionWalkProgram_succ_first {N : ℕ} (Q : Finset (Fin N × Fin N)) (hn : 2 ≤ N)
    (trials t : ℕ) (x : Extension Q) :
    extensionWalkProgram Q hn trials (t + 1) x =
      (extensionStepProgram Q hn trials x).bind (extensionWalkProgram Q hn trials t) := by
  induction t generalizing x with
  | zero => simp [extensionWalkProgram, BitProgram.bind, BitProgram.bind_ret]
  | succ t ih =>
    change (extensionWalkProgram Q hn trials (t + 1) x).bind (extensionStepProgram Q hn trials) = _
    rw [ih, BitProgram.bind_assoc]
    rfl

theorem extensionWalkProgram_run_succ {N : ℕ} (Q : Finset (Fin N × Fin N)) (hn : 2 ≤ N)
    (trials t : ℕ) (x : Extension Q) (tape : ℕ → Fin 2) (offset : ℕ) :
    (extensionWalkProgram Q hn trials (t + 1) x).run tape offset =
      (extensionWalkProgram Q hn trials t ((extensionStepProgram Q hn trials x).run tape offset).1).run
        tape ((extensionStepProgram Q hn trials x).run tape offset).2 := by
  rw [extensionWalkProgram_succ_first, BitProgram.run_bind]

theorem extensionStepProgram_offset_bounds {N : ℕ} (Q : Finset (Fin N × Fin N)) (hn : 2 ≤ N)
    (trials : ℕ) (x : Extension Q) (tape : ℕ → Fin 2) (offset : ℕ) :
    offset ≤ ((extensionStepProgram Q hn trials x).run tape offset).2 ∧
      ((extensionStepProgram Q hn trials x).run tape offset).2 ≤
        offset + trials * rejectionBits (extensionLabelCount N) := by
  have hh := (extensionStepProgram Q hn trials x).run_bits_le tape offset
  exact ⟨hh.1, hh.2.trans (Nat.add_le_add_left (extensionStepProgram_bits Q hn trials x) offset)⟩

end GeneralizedSorting
