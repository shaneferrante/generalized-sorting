import OptimalSorting.CallTraceComposition

namespace OptimalSorting.CallTrace
open Model FiniteProgram FairCompiler
variable {n : ℕ} {G : Graph n} {α β γ δ : Type}

/-- Compose calls whose machine values use concrete representations of the
values returned by the paper program. The representations may be many-to-one. -/
theorem Traces.bind_mapped {p : FiniteProgram G β} {h : Hidden G} {bits : ℕ → Bool} {cap i : ℕ} {v : Result α}
    (decode : α → β) (output : γ → δ) (hp : Traces p h bits cap i (v.map decode)) (hi : i≤v.next)
    (k : β → FiniteProgram G δ) (g : α → Result γ)
    (hg : ∀ x, v.value=some x → Traces (k (decode x)) h bits v.cap v.next ((g x).map output) ∧ v.next≤(g x).next) :
    Traces (p.bind k) h bits cap i ((v.bind g).map output) := by
  intro ε rescue cont
  rw [ColumnDraw.bind_assoc,hp]
  cases hv : v.value with
  | none => simp only [Result.bind,Result.map,Result.resume,hv,Option.elim,Option.map_none]
  | some x =>
    obtain ⟨law,hj⟩ := hg x hv
    simp only [Result.bind,Result.map,Result.resume,hv,Option.elim,Option.map_some]
    rw [law rescue cont]
    dsimp only [Result.map,Result.resume,Option.elim]
    congr 1 <;> omega

end OptimalSorting.CallTrace
