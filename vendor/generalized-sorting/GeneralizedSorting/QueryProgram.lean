import GeneralizedSorting.TestSampling

/-! Typed legal-query/random-bit programs and their execution semantics.
The public program contains only legal graph-edge queries. Hidden answers enter
through the oracle argument to the interpreter/law, not as input to its syntax.
Resource counts here charge queries and bits, not arbitrary pure computations.
-/

namespace GeneralizedSorting

inductive QueryProgram {N : ℕ} (G : Input N) (α : Type*) where
  | ret : α → QueryProgram G α
  | flip : (Fin 2 → QueryProgram G α) → QueryProgram G α
  | ask : Query G → (Bool → QueryProgram G α) → QueryProgram G α

def QueryProgram.bind {N : ℕ} {G : Input N} {α β : Type*}
    (p : QueryProgram G α) (f : α → QueryProgram G β) : QueryProgram G β :=
  match p with
  | .ret a => f a
  | .flip branch => .flip (fun b => (branch b).bind f)
  | .ask q branch => .ask q (fun b => (branch b).bind f)

def QueryProgram.map {N : ℕ} {G : Input N} {α β : Type*}
    (p : QueryProgram G α) (f : α → β) : QueryProgram G β := p.bind (fun a => .ret (f a))

noncomputable def QueryProgram.law {N : ℕ} {G : Input N} {α : Type*}
    (oracle : Query G → Bool) : QueryProgram G α → PMF α
  | .ret a => PMF.pure a
  | .flip branch => (PMF.uniformOfFintype (Fin 2)).bind (fun b => (branch b).law oracle)
  | .ask q branch => (branch (oracle q)).law oracle

def QueryProgram.queryCount {N : ℕ} {G : Input N} {α : Type*} : QueryProgram G α → ℕ
  | .ret _ => 0
  | .flip branch => max (branch 0).queryCount (branch 1).queryCount
  | .ask _ branch => 1 + max (branch false).queryCount (branch true).queryCount

def QueryProgram.bitCount {N : ℕ} {G : Input N} {α : Type*} : QueryProgram G α → ℕ
  | .ret _ => 0
  | .flip branch => 1 + max (branch 0).bitCount (branch 1).bitCount
  | .ask _ branch => max (branch false).bitCount (branch true).bitCount

structure QueryRun (α : Type*) where
  value : α
  nextBit : ℕ
  queries : ℕ

def QueryProgram.run {N : ℕ} {G : Input N} {α : Type*}
    (p : QueryProgram G α) (oracle : Query G → Bool) (tape : ℕ → Fin 2) (offset : ℕ) : QueryRun α :=
  match p with
  | .ret a => ⟨a, offset, 0⟩
  | .flip branch => (branch (tape offset)).run oracle tape (offset + 1)
  | .ask q branch =>
    let result := (branch (oracle q)).run oracle tape offset
    { result with queries := result.queries + 1 }

theorem QueryProgram.run_resource_bounds {N : ℕ} {G : Input N} {α : Type*}
    (p : QueryProgram G α) (oracle : Query G → Bool) (tape : ℕ → Fin 2) (offset : ℕ) :
    offset ≤ (p.run oracle tape offset).nextBit ∧
    (p.run oracle tape offset).nextBit ≤ offset + p.bitCount ∧
    (p.run oracle tape offset).queries ≤ p.queryCount := by
  induction p generalizing offset with
  | ret a => simp [run, bitCount, queryCount]
  | flip branch ih =>
    have h := ih (tape offset) (offset + 1)
    have hb : (branch (tape offset)).bitCount ≤ max (branch 0).bitCount (branch 1).bitCount := by
      have he : tape offset = 0 ∨ tape offset = 1 := by omega
      rcases he with he | he
      · rw [he]; exact le_max_left _ _
      · rw [he]; exact le_max_right _ _
    have hq : (branch (tape offset)).queryCount ≤ max (branch 0).queryCount (branch 1).queryCount := by
      have he : tape offset = 0 ∨ tape offset = 1 := by omega
      rcases he with he | he
      · rw [he]; exact le_max_left _ _
      · rw [he]; exact le_max_right _ _
    simp only [run, bitCount, queryCount]
    omega
  | ask q branch ih =>
    have h := ih (oracle q) offset
    have hb : (branch (oracle q)).bitCount ≤ max (branch false).bitCount (branch true).bitCount := by
      cases oracle q
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hq : (branch (oracle q)).queryCount ≤ max (branch false).queryCount (branch true).queryCount := by
      cases oracle q
      · exact le_max_left _ _
      · exact le_max_right _ _
    simp only [run, bitCount, queryCount]
    omega

theorem QueryProgram.law_bind {N : ℕ} {G : Input N} {α β : Type*}
    (p : QueryProgram G α) (f : α → QueryProgram G β) (oracle : Query G → Bool) :
    (p.bind f).law oracle = (p.law oracle).bind (fun a => (f a).law oracle) := by
  induction p with
  | ret a => simp [bind, law, PMF.pure_bind]
  | flip branch ih =>
    simp only [bind, law, PMF.bind_bind]
    simp_rw [ih]
  | ask q branch ih => exact ih (oracle q)

theorem QueryProgram.law_map {N : ℕ} {G : Input N} {α β : Type*}
    (p : QueryProgram G α) (f : α → β) (oracle : Query G → Bool) :
    (p.map f).law oracle = (p.law oracle).map f := by
  rw [map, law_bind]
  rfl

theorem QueryProgram.bind_queries_le {N : ℕ} {G : Input N} {α β : Type*}
    (p : QueryProgram G α) (f : α → QueryProgram G β) (B : ℕ)
    (hf : ∀ a, (f a).queryCount ≤ B) : (p.bind f).queryCount ≤ p.queryCount + B := by
  induction p with
  | ret a => simpa [bind, queryCount] using hf a
  | flip branch ih =>
    simp only [bind, queryCount]
    have h0 := ih 0
    have h1 := ih 1
    omega
  | ask q branch ih =>
    simp only [bind, queryCount]
    have h0 := ih false
    have h1 := ih true
    omega

theorem QueryProgram.bind_bits_le {N : ℕ} {G : Input N} {α β : Type*}
    (p : QueryProgram G α) (f : α → QueryProgram G β) (B : ℕ)
    (hf : ∀ a, (f a).bitCount ≤ B) : (p.bind f).bitCount ≤ p.bitCount + B := by
  induction p with
  | ret a => simpa [bind, bitCount] using hf a
  | flip branch ih =>
    simp only [bind, bitCount]
    have h0 := ih 0
    have h1 := ih 1
    omega
  | ask q branch ih =>
    simp only [bind, bitCount]
    have h0 := ih false
    have h1 := ih true
    omega

def QueryProgram.fromBits {N : ℕ} (G : Input N) {α : Type*} : BitProgram α → QueryProgram G α
  | .ret a => .ret a
  | .flip branch => .flip (fun b => fromBits G (branch b))

theorem QueryProgram.map_queries_le {N : ℕ} {G : Input N} {α β : Type*}
    (p : QueryProgram G α) (f : α → β) : (p.map f).queryCount ≤ p.queryCount := by
  simpa [map, queryCount] using p.bind_queries_le (fun a => .ret (f a)) 0 (fun _ => le_rfl)

theorem QueryProgram.map_bits_le {N : ℕ} {G : Input N} {α β : Type*}
    (p : QueryProgram G α) (f : α → β) : (p.map f).bitCount ≤ p.bitCount := by
  simpa [map, bitCount] using p.bind_bits_le (fun a => .ret (f a)) 0 (fun _ => le_rfl)

theorem QueryProgram.fromBits_law {N : ℕ} (G : Input N) {α : Type*}
    (p : BitProgram α) (oracle : Query G → Bool) : (fromBits G p).law oracle = p.law := by
  induction p with
  | ret a => rfl
  | flip branch ih => simp only [fromBits, law, BitProgram.law]; simp_rw [ih]

theorem QueryProgram.fromBits_queries {N : ℕ} (G : Input N) {α : Type*}
    (p : BitProgram α) : (fromBits G p).queryCount = 0 := by
  induction p with
  | ret a => rfl
  | flip branch ih => simp [fromBits, queryCount, ih]

theorem QueryProgram.fromBits_bits {N : ℕ} (G : Input N) {α : Type*}
    (p : BitProgram α) : (fromBits G p).bitCount = p.bitCount := by
  induction p with
  | ret a => rfl
  | flip branch ih => simp [fromBits, bitCount, BitProgram.bitCount, ih]

end GeneralizedSorting
