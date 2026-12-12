import OptimalSorting.ColumnDraw

namespace OptimalSorting.SamplerProduct
open Model FiniteProgram FairCompiler VectorDraw
variable {n : ℕ} {G : Graph n} {α β δ ε : Type}

/-- A sampler either returns its data or stops for rescue, with both the new
rejection allowance and the first unread coin. -/
abbrev Step (α : Type) := ℕ → ℕ → Outcome α
def Advances (p : Step α) := ∀ cap i, i ≤ (p cap i).next
def CapBound (p : Step α) (N : ℕ) := ∀ cap i, (p cap i).cap ≤ cap+N

def both (p : Step α) (q : Step β) : Step (α × β) := fun cap i =>
  let v := p cap i
  match v.value with
  | none => ⟨none,v.cap,v.next⟩
  | some x =>
    let z := q v.cap v.next
    ⟨z.value.map (fun y => (x,y)),z.cap,z.next⟩

theorem advances_both {p : Step α} {q : Step β} (hp : Advances p) (hq : Advances q) : Advances (both p q) := by
  intro cap i; simp only [both]; split
  · exact hp cap i
  · exact (hp cap i).trans (hq _ _)

theorem cap_both {p : Step α} {q : Step β} {N M : ℕ} (hp : CapBound p N) (hq : CapBound q M) :
    CapBound (both p q) (N+M) := by
  intro cap i; have ha := hp cap i
  have hb := hq (p cap i).cap (p cap i).next
  simp only [both]; split <;> dsimp only <;> omega

def Realizes (h : Hidden G) (bits : ℕ → Bool) (p : FiniteProgram G δ) (sample : Step α) (interpret : α → δ) : Prop :=
  ∀ {γ : Type} (rescue : Program G γ) (finish : δ → FiniteProgram G γ) (cap i : ℕ),
    let v := sample cap i
    let after := match v.value with
      | none => rescue
      | some x => compile rescue (finish (interpret x)) v.cap
    let z := Model.run h bits after v.next
    Model.run h bits (compile rescue (p.bind finish) cap) i = ⟨z.value,z.queries,v.next-i+z.bits⟩

theorem realizes_both {h : Hidden G} {bits : ℕ → Bool} {p : FiniteProgram G δ} {q : FiniteProgram G ε}
    {f : Step α} {g : Step β} {u : α → δ} {v : β → ε} (hp : Realizes h bits p f u) (hq : Realizes h bits q g v)
    (hf : Advances f) (hg : Advances g) :
    Realizes h bits (product p q) (both f g) (fun z => (u z.1,v z.2)) := by
  intro γ rescue finish cap i
  let x := f cap i
  let y := g x.cap x.next
  let k := fun a => q.bind (fun b => finish (a,b))
  have he : (product p q).bind finish = p.bind k := by
    unfold product; rw [ColumnDraw.bind_assoc]; congr 1; funext a; exact bind_map ..
  have hi : i ≤ x.next := hf cap i
  have hj : x.next ≤ y.next := hg _ _
  dsimp only; rw [he,hp]
  cases hx : x.value with
  | none =>
    simp only [both,← show x = f cap i from rfl,hx]
  | some a =>
    have hh := hq rescue (fun b => finish (u a,b)) x.cap x.next
    simp only [both,← show x = f cap i from rfl,hx,k,hh,← show y = g x.cap x.next from rfl]
    cases y.value <;> simp only [Option.map_some,Option.map_none] <;> congr 1 <;> omega

end OptimalSorting.SamplerProduct
