import OptimalSorting.ScreenedPairMachine

namespace OptimalSorting.CallTrace
open Model FiniteProgram FairCompiler PairSampling
variable {n : ℕ} {G : Graph n} {α β δ γ : Type}

/-- A failed integer draw transfers control to rescue. A successful draw
can still return an algorithmic failure as part of the value. -/
structure Result (α : Type) where
  value : Option α
  queries : ℕ
  cap : ℕ
  next : ℕ

def Result.resume (v : Result α) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ)
    (rescue : Program G β) (k : α → FiniteProgram G β) : Model.Run β :=
  let z := Model.run h bits (v.value.elim rescue (fun x => compile rescue (k x) v.cap)) v.next
  ⟨z.value,v.queries+z.queries,v.next-i+z.bits⟩

def Traces (p : FiniteProgram G α) (h : Hidden G) (bits : ℕ → Bool) (cap i : ℕ) (v : Result α) : Prop :=
  ∀ {β : Type} (rescue : Program G β) (k : α → FiniteProgram G β),
    Model.run h bits (compile rescue (p.bind k) cap) i = v.resume h bits i rescue k

def sampled (v : VectorDraw.Outcome α) (f : α → Model.Run β) : Result β :=
  ⟨v.value.map (fun w => (f w).value),(v.value.map (fun w => (f w).queries)).getD 0,v.cap,v.next⟩

theorem fixed_bind (p : Program G α) (h : Hidden G) (fixed bits : ℕ → Bool) (j cap i : ℕ)
    (rescue : Program G β) (k : α → FiniteProgram G β) :
    let a := Model.run h fixed p j
    let z := Model.run h bits (compile rescue (k a.value) cap) i
    Model.run h bits (compile rescue ((ofFixed fixed p j).bind k) cap) i = ⟨z.value,a.queries+z.queries,z.bits⟩ := by
  induction p generalizing j with
  | done => simp [ofFixed,FiniteProgram.bind,Model.run]
  | ask e f ih => simp only [ofFixed,FiniteProgram.bind,compile,Model.run,ih]; congr 1; omega
  | coin f ih => simpa only [Model.run,ofFixed] using ih _ (j+1)

theorem after_component (b : Component G α δ) (args : GeneralizedSorting.Machine.Store 49) (ok : Checked b args)
    (post : δ → Program G β) (h : Hidden G) (bits : ℕ → Bool) (cap i : ℕ) :
    let v := b.path (SamplerWork.coinTape bits) cap i
    Traces (b.program.bind (fun x => ofFixed (fun _ => false) (post x) 0)) h bits cap i
      (sampled v (fun w => Model.run h (fun _ => false) (post (b.interpret w)) 0)) := by
  intro v γ rescue k
  rw [ColumnDraw.bind_assoc,ok.agrees h bits rescue _ cap i]
  simp only [sampled,Result.resume,← show v = b.path (SamplerWork.coinTape bits) cap i from rfl]
  cases hv : v.value <;> simp only [Option.map_none,Option.getD_none,Option.map_some,Option.getD_some,Option.elim,Nat.zero_add,fixed_bind]

end OptimalSorting.CallTrace
