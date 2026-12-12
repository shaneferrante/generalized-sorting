import OptimalSorting.MappedCallTrace

namespace OptimalSorting.CallTrace
open Model FiniteProgram FairCompiler
variable {n : ℕ} {G : Graph n} {α β γ : Type}

def Result.reject (v : Result α) (β : Type) : Result β := ⟨none,v.queries,v.cap,v.next⟩
def Result.prepend (v : Result α) (w : Result β) : Result β := ⟨w.value,v.queries+w.queries,w.cap,w.next⟩

theorem Traces.bind_reject {p : FiniteProgram G α} {h : Hidden G} {bits : ℕ → Bool} {cap i : ℕ}
    {v : Result α} (hp : Traces p h bits cap i v) (failed : v.value=none) (k : α → FiniteProgram G β) :
    Traces (p.bind k) h bits cap i (v.reject β) := by
  intro γ rescue cont
  rw [ColumnDraw.bind_assoc,hp]
  simp [Result.resume,Result.reject,failed]

theorem Traces.bind_reached {p : FiniteProgram G α} {h : Hidden G} {bits : ℕ → Bool} {cap i : ℕ}
    {v : Result α} (hp : Traces p h bits cap i v) {x : α} (reached : v.value=some x) (hi : i≤v.next)
    (k : α → FiniteProgram G β) {w : Result β} (hw : Traces (k x) h bits v.cap v.next w) (hj : v.next≤w.next) :
    Traces (p.bind k) h bits cap i (v.prepend w) := by
  intro γ rescue cont
  rw [ColumnDraw.bind_assoc,hp]
  simp only [Result.resume,reached,Option.elim_some]
  rw [hw]
  dsimp only [Result.resume,Result.prepend]
  congr 1 <;> omega

end OptimalSorting.CallTrace
