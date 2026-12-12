import OptimalSorting.SamplerWork

namespace OptimalSorting.VectorDraw
open Model SampleCount FiniteProgram GeneralizedSorting FairCompiler
variable {n : ℕ} {G : Graph n} {α β : Type}

structure Outcome (α : Type) where
  value : Option α
  cap : ℕ
  next : ℕ

/-- Repeated draws with an increasing rejection allowance, ending at the first
failure or after all requested indices have been drawn. -/
def choices (d : ℕ) (tape : ℕ → Fin 2) : (k : ℕ) → ℕ → ℕ → Outcome (Tape k (Fin d))
  | 0, cap, i => ⟨some (fun j => j.elim0),cap,i⟩
  | k+1, cap, i =>
    let r := (boundedUniformProgram d cap).run tape i
    match r.1 with
    | none => ⟨none,cap,r.2⟩
    | some x =>
      let z := choices d tape k (cap+1) r.2
      ⟨z.value.map (Fin.cons (α := fun _ => Fin d) x),z.cap,z.next⟩

theorem next_ge (d : ℕ) (tape : ℕ → Fin 2) (k cap i : ℕ) : i ≤ (choices d tape k cap i).next := by
  induction k generalizing i cap with
  | zero => exact le_rfl
  | succ k ih =>
    have hh := ((boundedUniformProgram d cap).run_bits_le tape i).1
    simp only [choices]
    split
    · exact hh
    · exact hh.trans (ih _ _)

theorem cap_bound (d : ℕ) (tape : ℕ → Fin 2) (k cap i : ℕ) : (choices d tape k cap i).cap ≤ cap+k := by
  induction k generalizing i cap with
  | zero => simp [choices]
  | succ k ih =>
    simp only [choices]
    split
    · exact Nat.le_add_right .. 
    · exact (ih _ _).trans_eq (by omega)

theorem bind_map {γ : Type} (p : FiniteProgram G α) (g : α → β) (k : β → FiniteProgram G γ) :
    (p.map g).bind k = p.bind (fun x => k (g x)) := by
  induction p with
  | done => rfl
  | ask e l ih => change FiniteProgram.ask e _ = FiniteProgram.ask e _; congr 1; funext b; exact ih b
  | draw d hd l ih => change FiniteProgram.draw d hd _ = FiniteProgram.draw d hd _; congr 1; funext j; exact ih j

/-- A vector of mapped slots with an arbitrary continuation. The equation
accounts for the tape offset and query count even when the rescue program
itself makes queries or consumes more bits. -/
theorem compile_vector {d : ℕ} (hd : 0<d) (f : Fin d → α) (h : Hidden G) (bits : ℕ → Bool)
    (rescue : Program G β) (k cap i : ℕ) (finish : Tape k α → FiniteProgram G β) :
    let v := choices d (SamplerWork.coinTape bits) k cap i
    let after := match v.value with
      | none => rescue
      | some w => compile rescue (finish (fun j => f (w j))) v.cap
    let z := Model.run h bits after v.next
    Model.run h bits (compile rescue ((((slot d hd).map f).vector k).bind finish) cap) i =
      ⟨z.value,z.queries,v.next-i+z.bits⟩ := by
  induction k generalizing i cap with
  | zero =>
    simp only [choices,vector,FiniteProgram.bind,Nat.sub_self,Nat.zero_add]
    congr 3
    funext j
    exact j.elim0
  | succ k ih =>
    have hstart : ((((slot d hd).map f).vector (k+1)).bind finish) =
        .draw d hd (fun x => ((((slot d hd).map f).vector k).bind
          (fun w => finish (Fin.cons (α := fun _ => α) (f x) w)))) := by
      change FiniteProgram.draw d hd _ = FiniteProgram.draw d hd _
      congr 1; funext x
      exact bind_map _ _ _
    rw [hstart,compile,SamplerWork.withBits_run]
    let r := (boundedUniformProgram d cap).run (SamplerWork.coinTape bits) i
    have hi : i≤r.2 := ((boundedUniformProgram d cap).run_bits_le _ i).1
    cases hv : r.1 with
    | none =>
      have hh : ((boundedUniformProgram d cap).run (SamplerWork.coinTape bits) i).1 = none := hv
      simp [choices,hh]
    | some x =>
      let v := choices d (SamplerWork.coinTape bits) k (cap+1) r.2
      have hn : r.2 ≤ v.next := next_ge .. 
      have eqv (w : Tape k (Fin d)) :
          (fun j => f (Fin.cons (α := fun _ => Fin d) x w j)) =
          Fin.cons (α := fun _ => α) (f x) (fun j => f (w j)) := by
        funext j; exact Fin.cases rfl (fun _ => rfl) j
      have hmath (b : ℕ) : r.2-i+(v.next-r.2+b) = v.next-i+b := by omega
      simp only [choices,← show r = (boundedUniformProgram d cap).run (SamplerWork.coinTape bits) i from rfl,
        hv,ih,← show v = choices d (SamplerWork.coinTape bits) k (cap+1) r.2 from rfl,hmath]
      cases v.value <;> simp [eqv]

end OptimalSorting.VectorDraw
