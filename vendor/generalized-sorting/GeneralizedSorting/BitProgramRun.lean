import GeneralizedSorting.BitProgram

namespace GeneralizedSorting

theorem BitProgram.run_bind {α β : Type*} (p : BitProgram α) (f : α → BitProgram β)
    (tape : ℕ → Fin 2) (offset : ℕ) :
    (p.bind f).run tape offset = (f (p.run tape offset).1).run tape (p.run tape offset).2 := by
  induction p generalizing offset with
  | ret a => rfl
  | flip branch ih => simpa only [bind, run] using ih (tape offset) (offset + 1)

theorem BitProgram.run_map {α β : Type*} (p : BitProgram α) (f : α → β)
    (tape : ℕ → Fin 2) (offset : ℕ) :
    (p.map f).run tape offset = (f (p.run tape offset).1, (p.run tape offset).2) := by
  rw [map, run_bind]
  rfl

theorem drawBits_run (bits : ℕ) (tape : ℕ → Fin 2) (offset : ℕ) :
    (drawBits bits).run tape offset = ((fun i => tape (offset + i.val)), offset + bits) := by
  induction bits generalizing offset with
  | zero =>
    apply Prod.ext
    · funext i
      exact i.elim0
    · rfl
  | succ bits ih =>
    simp only [drawBits, BitProgram.run, BitProgram.run_map, ih]
    apply Prod.ext
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [Nat.add_comm, Nat.add_left_comm]
    · omega

theorem trialProgram_run (m : ℕ) (tape : ℕ → Fin 2) (offset : ℕ) :
    (trialProgram m).run tape offset =
      (acceptBelow m (binaryValue (fun i : Fin (rejectionBits m) => tape (offset + i.val))), offset + rejectionBits m) := by
  rw [trialProgram, BitProgram.run_map, drawBits_run]

end GeneralizedSorting
