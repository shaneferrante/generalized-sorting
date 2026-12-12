import GeneralizedSorting.BoundedRejection

/-! Fair-bit programs with a tape interpreter and a verified bit-count bound.
Only random-bit consumption is charged here. Arbitrary pure computations are
not thereby certified as constant-time machine operations.
-/

namespace GeneralizedSorting

inductive BitProgram (α : Type*) where
  | ret : α → BitProgram α
  | flip : (Fin 2 → BitProgram α) → BitProgram α

def BitProgram.bind {α β : Type*} (p : BitProgram α) (f : α → BitProgram β) : BitProgram β :=
  match p with
  | .ret a => f a
  | .flip branch => .flip (fun b => (branch b).bind f)

def BitProgram.map {α β : Type*} (p : BitProgram α) (f : α → β) : BitProgram β :=
  p.bind (fun a => .ret (f a))

noncomputable def BitProgram.law {α : Type*} : BitProgram α → PMF α
  | .ret a => PMF.pure a
  | .flip branch => (PMF.uniformOfFintype (Fin 2)).bind (fun b => (branch b).law)

def BitProgram.bitCount {α : Type*} : BitProgram α → ℕ
  | .ret _ => 0
  | .flip branch => 1 + max (branch 0).bitCount (branch 1).bitCount

def BitProgram.run {α : Type*} (p : BitProgram α) (tape : ℕ → Fin 2) (offset : ℕ) : α × ℕ :=
  match p with
  | .ret a => (a, offset)
  | .flip branch => (branch (tape offset)).run tape (offset + 1)

theorem BitProgram.run_bits_le {α : Type*} (p : BitProgram α) (tape : ℕ → Fin 2) (offset : ℕ) :
    offset ≤ (p.run tape offset).2 ∧ (p.run tape offset).2 ≤ offset + p.bitCount := by
  induction p generalizing offset with
  | ret a => simp [run, bitCount]
  | flip branch ih =>
    have h := ih (tape offset) (offset + 1)
    have hb : (branch (tape offset)).bitCount ≤ max (branch 0).bitCount (branch 1).bitCount := by
      have he : tape offset = 0 ∨ tape offset = 1 := by omega
      rcases he with he | he
      · rw [he]; exact le_max_left _ _
      · rw [he]; exact le_max_right _ _
    simp only [run, bitCount]
    omega

theorem BitProgram.law_bind {α β : Type*} (p : BitProgram α) (f : α → BitProgram β) :
    (p.bind f).law = p.law.bind (fun a => (f a).law) := by
  induction p with
  | ret a => simp [bind, law, PMF.pure_bind]
  | flip branch ih =>
    simp only [bind, law, PMF.bind_bind]
    simp_rw [ih]

theorem BitProgram.law_map {α β : Type*} (p : BitProgram α) (f : α → β) :
    (p.map f).law = p.law.map f := by
  rw [map, law_bind]
  rfl

theorem BitProgram.bind_bits_le {α β : Type*} (p : BitProgram α) (f : α → BitProgram β)
    (B : ℕ) (hf : ∀ a, (f a).bitCount ≤ B) : (p.bind f).bitCount ≤ p.bitCount + B := by
  induction p with
  | ret a => simpa [bind, bitCount] using hf a
  | flip branch ih =>
    simp only [bind, bitCount]
    have h0 := ih 0
    have h1 := ih 1
    omega

theorem BitProgram.map_bits_le {α β : Type*} (p : BitProgram α) (f : α → β) :
    (p.map f).bitCount ≤ p.bitCount := by
  simpa [map, bitCount] using p.bind_bits_le (fun a => .ret (f a)) 0 (fun _ => le_rfl)

def drawBits : (bits : ℕ) → BitProgram (Fin bits → Fin 2)
  | 0 => .ret (fun i => i.elim0)
  | bits + 1 => .flip (fun b => (drawBits bits).map (fun rest => Fin.cons b rest))

theorem drawBits_law (bits : ℕ) : (drawBits bits).law = fairBits bits := by
  induction bits with
  | zero => rfl
  | succ bits ih =>
    simp only [drawBits, BitProgram.law, BitProgram.law_map, ih, fairBits]

theorem drawBits_count (bits : ℕ) : (drawBits bits).bitCount ≤ bits := by
  induction bits with
  | zero => simp [drawBits, BitProgram.bitCount]
  | succ bits ih =>
    simp only [drawBits, BitProgram.bitCount]
    have h0 := (drawBits bits).map_bits_le (fun rest => (Fin.cons (0 : Fin 2) rest : Fin (bits + 1) → Fin 2))
    have h1 := (drawBits bits).map_bits_le (fun rest => (Fin.cons (1 : Fin 2) rest : Fin (bits + 1) → Fin 2))
    omega

def trialProgram (m : ℕ) : BitProgram (Option (Fin m)) :=
  (drawBits (rejectionBits m)).map (fun digits => acceptBelow m (binaryValue digits))

theorem trialProgram_law (m : ℕ) : (trialProgram m).law = rejectionTrial m := by
  rw [trialProgram, BitProgram.law_map, drawBits_law]
  rfl

theorem trialProgram_bits (m : ℕ) : (trialProgram m).bitCount ≤ rejectionBits m :=
  ((drawBits (rejectionBits m)).map_bits_le _).trans (drawBits_count _)

def retryProgram {α : Type*} (trial : BitProgram (Option α)) : ℕ → BitProgram (Option α)
  | 0 => .ret none
  | t + 1 => trial.bind (fun value => value.elim (retryProgram trial t) (fun a => .ret (some a)))

theorem retryProgram_law {α : Type*} (trial : BitProgram (Option α)) (t : ℕ) :
    (retryProgram trial t).law = retryNone trial.law t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [retryProgram, BitProgram.law_bind]
    change trial.law.bind _ = trial.law.bind _
    congr 1
    funext value
    cases value <;> simp [BitProgram.law, ih]

theorem retryProgram_bits {α : Type*} (trial : BitProgram (Option α)) (t : ℕ) :
    (retryProgram trial t).bitCount ≤ t * trial.bitCount := by
  induction t with
  | zero => simp [retryProgram, BitProgram.bitCount]
  | succ t ih =>
    unfold retryProgram
    have h := trial.bind_bits_le
      (fun value => value.elim (retryProgram trial t) (fun a => .ret (some a)))
      (t * trial.bitCount) (by
        intro value
        cases value with
        | none => exact ih
        | some a => simp [BitProgram.bitCount])
    nlinarith

def boundedUniformProgram (m trials : ℕ) : BitProgram (Option (Fin m)) :=
  retryProgram (trialProgram m) trials

theorem boundedUniformProgram_law (m trials : ℕ) :
    (boundedUniformProgram m trials).law = boundedUniform m trials := by
  rw [boundedUniformProgram, retryProgram_law, trialProgram_law]
  rfl

theorem boundedUniformProgram_bits (m trials : ℕ) :
    (boundedUniformProgram m trials).bitCount ≤ trials * rejectionBits m :=
  (retryProgram_bits (trialProgram m) trials).trans (Nat.mul_le_mul_left trials (trialProgram_bits m))

end GeneralizedSorting
