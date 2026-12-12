import OptimalSorting.CallTrace

namespace OptimalSorting.CallTrace
open Model FiniteProgram FairCompiler
variable {n : ℕ} {G : Graph n} {α β γ : Type}

def pure (x : α) (cap i : ℕ) : Result α := ⟨some x,0,cap,i⟩

def Result.bind (v : Result α) (f : α → Result β) : Result β :=
  match v.value with
  | none => ⟨none,v.queries,v.cap,v.next⟩
  | some x =>
    let z := f x
    ⟨z.value,v.queries+z.queries,z.cap,z.next⟩

def Result.map (v : Result α) (f : α → β) : Result β :=
  ⟨v.value.map f,v.queries,v.cap,v.next⟩

theorem traces_pure (x : α) (h : Hidden G) (bits : ℕ → Bool) (cap i : ℕ) :
    Traces (.done x) h bits cap i (pure x cap i) := by
  intro β rescue k
  simp [pure,Result.resume,FiniteProgram.bind]

theorem Traces.map {p : FiniteProgram G α} {h : Hidden G} {bits : ℕ → Bool} {cap i : ℕ} {v : Result α}
    (hp : Traces p h bits cap i v) (f : α → β) : Traces (p.map f) h bits cap i (v.map f) := by
  intro γ rescue k
  rw [VectorDraw.bind_map,hp]
  cases hv : v.value <;> simp only [Result.map,Result.resume,hv,Option.map_none,Option.map_some,Option.elim]

theorem Traces.bind {p : FiniteProgram G α} {h : Hidden G} {bits : ℕ → Bool} {cap i : ℕ} {v : Result α}
    (hp : Traces p h bits cap i v) (hi : i≤v.next) (f : α → FiniteProgram G β) (g : α → Result β)
    (hg : ∀ x, v.value=some x → Traces (f x) h bits v.cap v.next (g x) ∧ v.next≤(g x).next) :
    Traces (p.bind f) h bits cap i (v.bind g) := by
  intro γ rescue k
  rw [ColumnDraw.bind_assoc,hp]
  cases hv : v.value with
  | none => simp only [Result.bind,Result.resume,hv,Option.elim]
  | some x =>
    obtain ⟨hx,hj⟩ := hg x hv
    simp only [Result.bind,Result.resume,hv,Option.elim]
    rw [hx rescue k]
    dsimp only [Result.resume,Option.elim]
    congr 1 <;> omega

end OptimalSorting.CallTrace
