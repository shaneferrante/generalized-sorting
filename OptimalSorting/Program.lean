import OptimalSorting.Model

namespace OptimalSorting.Model
variable {n : ℕ} {G : Graph n} {α β : Type}

/-- Composing a legal program preserves the query alphabet and advances the fair
tape by exactly the number of bits consumed in the first computation. -/
def Program.bind (first : Program G α) (next : α → Program G β) : Program G β :=
  match first with
  | .done v => next v
  | .ask e cont => .ask e fun a => (cont a).bind next
  | .coin cont => .coin fun b => (cont b).bind next

theorem run_bind (h : Hidden G) (tape : ℕ → Bool) (first : Program G α)
    (next : α → Program G β) (i : ℕ) :
    let a := run h tape first i
    let b := run h tape (next a.value) (i+a.bits)
    run h tape (first.bind next) i = ⟨b.value,a.queries+b.queries,a.bits+b.bits⟩ := by
  induction first generalizing i with
  | done => simp [Program.bind,run]
  | ask e cont ih =>
    simp [Program.bind,run,ih,Nat.add_assoc,Nat.add_comm]
  | coin cont ih =>
    simp [Program.bind,run,ih,Nat.add_assoc,Nat.add_comm]

end OptimalSorting.Model
