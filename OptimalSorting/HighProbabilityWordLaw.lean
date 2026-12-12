import GeneralizedSorting.QueryCompiledRun
import GeneralizedSorting.QueryTapeLaw

/-! Sequential fair-coin semantics of a bounded-word query execution. A later
randomized computation starts at the physical cursor where the block stopped.
Equal observable laws therefore compose even when two implementations stop
at different positions on the same tape. -/
namespace OptimalSorting.HighProbability.WordLaw
open GeneralizedSorting QueryRAM
variable {N R w : ℕ} {G : Input N}

/-- Unroll actual word instructions, retaining every coin and legal oracle
operation. The returned counter is the absolute number of comparisons. -/
def instructions (G : Input N) [DecidableRel G.Adj] (p : WordProgram R w) :
    ℕ → RAM.WordConfig R w → ℕ → QueryProgram G (RAM.WordConfig R w × ℕ)
  | 0, s, q => .ret (s,q)
  | fuel+1, s, q =>
    match p[s.pc.val]? with
    | none => .ret (s,q)
    | some (.base (.pure i)) =>
      match RandomRAM.wordPureNext i s.state with
      | none => .ret (s,q)
      | some t => instructions G p fuel t q
    | some (.base (.flip r next)) => .flip fun b =>
      instructions G p fuel ⟨next,RandomRAM.wordWriteBit r b s.state⟩ q
    | some (.ask r u v next) =>
      match decodeQuery G (s.state.regs u).val (s.state.regs v).val with
      | none => .ret (s,q)
      | some e => .ask e fun b =>
        instructions G p fuel ⟨next,RandomRAM.wordWriteBit r (if b then 1 else 0) s.state⟩ (q+1)

theorem instructions_run [DecidableRel G.Adj] (p : WordProgram R w) (oracle : Query G → Bool)
    (bits : ℕ → Fin 2) (fuel : ℕ) (s : RAM.WordConfig R w) (i q : ℕ) :
    let z := wordRun G p oracle bits fuel ⟨s,i,q⟩
    let path := (instructions G p fuel s q).run oracle bits i
    path.value=(z.value,z.queries) ∧ path.nextBit=z.nextBit ∧ q+path.queries=z.queries := by
  induction fuel generalizing s i q with
  | zero => exact ⟨rfl,rfl,Nat.add_zero _⟩
  | succ k ih =>
    cases pc : p[s.pc.val]? with
    | none => simp [instructions,wordRun,wordStep,pc,QueryProgram.run]
    | some op =>
      cases op with
      | base op =>
        cases op with
        | pure op =>
          cases step : RandomRAM.wordPureNext op s.state with
          | none => simp [instructions,wordRun,wordStep,pc,step,QueryProgram.run]
          | some v => simpa only [instructions,wordRun,wordStep,pc,step,Option.map_some] using ih v i q
        | flip r dest =>
          simpa only [instructions,wordRun,wordStep,pc,QueryProgram.run] using
            ih ⟨dest,RandomRAM.wordWriteBit r (bits i) s.state⟩ (i+1) q
      | ask r u v dest =>
        cases edge : decodeQuery G (s.state.regs u).val (s.state.regs v).val with
        | none => simp [instructions,wordRun,wordStep,pc,edge,QueryProgram.run]
        | some e =>
          simp only [instructions,wordRun,wordStep,pc,edge,Option.map_some,QueryProgram.run]
          obtain ⟨value,cursor,count⟩ := ih
            ⟨dest,RandomRAM.wordWriteBit r (if oracle e then 1 else 0) s.state⟩ i (q+1)
          exact ⟨value,cursor,(by omega)⟩

def block (G : Input N) [DecidableRel G.Adj] (b : Block R) (c x y : Fin R)
    (heap : Machine.HeapState R) (fuel q : ℕ) :=
  instructions G ((b.closed c x y).map (Instruction.toWords (RAM.wordWidth (b.compilationBound heap fuel))))
    (8*fuel) (b.wordInitial heap fuel 0 q).value q

theorem block_run [DecidableRel G.Adj] (b : Block R) (c x y : Fin R) (heap : Machine.HeapState R)
    (fuel q : ℕ) (oracle : Query G → Bool) (tape : ℕ → Fin 2) (i : ℕ) :
    let z := b.wordResult G c x y heap fuel oracle tape i q
    let t := (block G b c x y heap fuel q).run oracle tape i
    t.value=(z.value,z.queries) ∧ t.nextBit=z.nextBit ∧ q+t.queries=z.queries :=
  instructions_run _ _ _ _ _ _ _

/-- Public comparison counter for a specification tree. -/
def counted {α : Type*} : QueryProgram G α → ℕ → QueryProgram G (α × ℕ)
  | .ret v,q => .ret (v,q)
  | .flip f,q => .flip fun b => counted (f b) q
  | .ask e f,q => .ask e fun b => counted (f b) (q+1)

theorem counted_run {α : Type*} (p : QueryProgram G α) (oracle : Query G → Bool)
    (bits : ℕ → Fin 2) (i q : ℕ) :
    let z := p.run oracle bits i
    let v := (counted p q).run oracle bits i
    v.value=(z.value,q+z.queries) ∧ v.nextBit=z.nextBit ∧ v.queries=z.queries := by
  induction p generalizing i q with
  | ret => simp [counted,QueryProgram.run]
  | flip f ih => exact ih (bits i) (i+1) q
  | ask e f ih =>
    simp only [counted,QueryProgram.run]
    obtain ⟨v,cursor,queries⟩ := ih (oracle e) i (q+1)
    exact ⟨v.trans (congrArg (Prod.mk _) (by omega)),cursor,congrArg (·+1) queries⟩

/-- A continuation can depend on everything exposed by the first call. Its
randomness is fresh at the actual stopping position of either implementation. -/
theorem continue_law {α β γ δ : Type*} (p : QueryProgram G α) (s : QueryProgram G β)
    (oracle : Query G → Bool) (f : α → γ) (g : β → γ) (next : γ → QueryProgram G δ)
    (agree : ∀ tape, f (p.run oracle tape 0).value = g (s.run oracle tape 0).value) :
    (p.bind (fun x => next (f x))).law oracle = (s.bind (fun x => next (g x))).law oracle := by
  have law := QueryProgram.observed_law_eq p s oracle f g agree
  simp only [QueryProgram.law_bind]
  simpa only [PMF.bind_map,Function.comp_def] using
    congrArg (fun μ : PMF γ => μ.bind (fun y => (next y).law oracle)) law

end OptimalSorting.HighProbability.WordLaw
