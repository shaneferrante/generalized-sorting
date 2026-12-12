import GeneralizedSorting.RandomRamWords
import GeneralizedSorting.QueryProgram

/-! Candidate QUERY-RAM-001. Query operands are raw binary endpoint registers.
Invalid endpoints/nonedges trap without an oracle response. The domain guard
specifies legal device calls; unary-to-binary conversion must be charged by
the eventual compiler. No arbitrary-function instruction is introduced. -/

namespace GeneralizedSorting.QueryRAM

def decodeQuery {N : ℕ} (G : Input N) [DecidableRel G.Adj] (u v : ℕ) : Option (Query G) :=
  if hu : u < N then
    if hv : v < N then
      if ha : G.Adj ⟨u, hu⟩ ⟨v, hv⟩ then some ⟨⟨u, hu⟩, ⟨v, hv⟩, ha⟩ else none
    else none
  else none

theorem decodeQuery_query {N : ℕ} (G : Input N) [DecidableRel G.Adj] (q : Query G) :
    decodeQuery G q.tail.val q.head.val = some q := by
  cases q with
  | mk u v ha => simp [decodeQuery, u.isLt, v.isLt, ha]

theorem decodeQuery_endpoints {N : ℕ} (G : Input N) [DecidableRel G.Adj]
    (u v : ℕ) (q : Query G) (hq : decodeQuery G u v = some q) :
    q.tail.val = u ∧ q.head.val = v := by
  unfold decodeQuery at hq
  split_ifs at hq with hu hv ha; simp_all
  cases hq
  exact ⟨rfl, rfl⟩

inductive Instruction (R : ℕ) where
  | base : RandomRAM.Instruction R → Instruction R
  | ask : Fin R → Fin R → Fin R → ℕ → Instruction R
  deriving DecidableEq, Repr

abbrev Program (R : ℕ) := List (Instruction R)
abbrev Config (R : ℕ) := QueryRun (RAM.Config R)

def step {N R : ℕ} (G : Input N) [DecidableRel G.Adj] (p : Program R)
    (oracle : Query G → Bool) (tape : ℕ → Fin 2) (s : Config R) : Option (Config R) :=
  match p[s.value.pc]? with
  | none => none
  | some (.base (.pure i)) => (RandomRAM.pureNext i s.value.state).map (fun t => {s with value := t})
  | some (.base (.flip r next)) => some ⟨⟨next, RandomRAM.writeBit r (tape s.nextBit) s.value.state⟩, s.nextBit + 1, s.queries⟩
  | some (.ask r u v next) => (decodeQuery G (s.value.state.regs u) (s.value.state.regs v)).map (fun q =>
      ⟨⟨next, RandomRAM.writeBit r (if oracle q then 1 else 0) s.value.state⟩, s.nextBit, s.queries + 1⟩)

def run {N R : ℕ} (G : Input N) [DecidableRel G.Adj] (p : Program R)
    (oracle : Query G → Bool) (tape : ℕ → Fin 2) : ℕ → Config R → Config R
  | 0, s => s
  | fuel + 1, s => match step G p oracle tape s with
      | none => s
      | some t => run G p oracle tape fuel t

/-- Semantic unfolding, not an arbitrary-continuation machine instruction. -/
def program {N R : ℕ} (G : Input N) [DecidableRel G.Adj] (p : Program R) :
    ℕ → RAM.Config R → QueryProgram G (RAM.Config R)
  | 0, s => .ret s
  | fuel + 1, s => match p[s.pc]? with
      | none => .ret s
      | some (.base (.pure i)) => match RandomRAM.pureNext i s.state with
          | none => .ret s
          | some t => program G p fuel t
      | some (.base (.flip r next)) => .flip (fun b => program G p fuel ⟨next, RandomRAM.writeBit r b s.state⟩)
      | some (.ask r u v next) => match decodeQuery G (s.state.regs u) (s.state.regs v) with
          | none => .ret s
          | some q => .ask q (fun b => program G p fuel ⟨next, RandomRAM.writeBit r (if b then 1 else 0) s.state⟩)

theorem program_run {N R : ℕ} (G : Input N) [DecidableRel G.Adj] (p : Program R)
    (fuel : ℕ) (oracle : Query G → Bool) (tape : ℕ → Fin 2) (s : RAM.Config R) (offset queries : ℕ) :
    let result := (program G p fuel s).run oracle tape offset
    run G p oracle tape fuel ⟨s, offset, queries⟩ = ⟨result.value, result.nextBit, queries + result.queries⟩ := by
  induction fuel generalizing s offset queries with
  | zero => simp [program, run, QueryProgram.run]
  | succ fuel ih =>
    cases hp : p[s.pc]? with
    | none => simp [program, run, step, hp, QueryProgram.run]
    | some i =>
      cases i with
      | base i =>
        cases i with
        | flip r next => simp [program, run, step, hp, QueryProgram.run, ih]
        | pure i =>
          cases hn : RandomRAM.pureNext i s.state <;>
            simp [program, run, step, hp, hn, QueryProgram.run, ih]
      | ask r u v next =>
        cases hq : decodeQuery G (s.state.regs u) (s.state.regs v) <;>
          simp [program, run, step, hp, hq, QueryProgram.run, ih, Nat.add_assoc, Nat.add_comm]

theorem program_resources {N R : ℕ} (G : Input N) [DecidableRel G.Adj] (p : Program R)
    (fuel : ℕ) (s : RAM.Config R) :
    (program G p fuel s).queryCount ≤ fuel ∧ (program G p fuel s).bitCount ≤ fuel := by
  induction fuel generalizing s with
  | zero => simp [program, QueryProgram.queryCount, QueryProgram.bitCount]
  | succ fuel ih =>
    cases hp : p[s.pc]? with
    | none => simp [program, hp, QueryProgram.queryCount, QueryProgram.bitCount]
    | some i =>
      cases i with
      | base i =>
        cases i with
        | pure i =>
          cases hn : RandomRAM.pureNext i s.state with
          | none => simp [program, hp, hn, QueryProgram.queryCount, QueryProgram.bitCount]
          | some t =>
            simpa only [program, hp, hn] using
              And.intro ((ih t).1.trans (Nat.le_succ fuel)) ((ih t).2.trans (Nat.le_succ fuel))
        | flip r next =>
          have h0 := ih ⟨next, RandomRAM.writeBit r 0 s.state⟩
          have h1 := ih ⟨next, RandomRAM.writeBit r 1 s.state⟩
          simp only [program, hp, QueryProgram.queryCount, QueryProgram.bitCount]
          omega
      | ask r u v next =>
        cases hq : decodeQuery G (s.state.regs u) (s.state.regs v) with
        | none => simp [program, hp, hq, QueryProgram.queryCount, QueryProgram.bitCount]
        | some q =>
          have h0 := ih ⟨next, RandomRAM.writeBit r 0 s.state⟩
          have h1 := ih ⟨next, RandomRAM.writeBit r 1 s.state⟩
          simp only [program, hp, hq, QueryProgram.queryCount, QueryProgram.bitCount, Bool.false_eq_true, if_false, if_true]
          omega

def embed {R : ℕ} (p : RandomRAM.Program R) : Program R := p.map Instruction.base

theorem program_embed {N R : ℕ} (G : Input N) [DecidableRel G.Adj] (p : RandomRAM.Program R)
    (fuel : ℕ) (s : RAM.Config R) :
    program G (embed p) fuel s = QueryProgram.fromBits G (RandomRAM.program p fuel s) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    simp only [embed] at ih
    simp only [program, embed, List.getElem?_map]
    cases hp : p[s.pc]? with
    | none => simp [hp, RandomRAM.program, QueryProgram.fromBits]
    | some i =>
      cases i with
      | pure i =>
        cases hn : RandomRAM.pureNext i s.state <;>
          simp [hp, hn, RandomRAM.program, QueryProgram.fromBits, ih]
      | flip r next => simp [hp, RandomRAM.program, QueryProgram.fromBits, ih]

inductive Steps {N R : ℕ} (G : Input N) [DecidableRel G.Adj] (p : Program R)
    (oracle : Query G → Bool) (tape : ℕ → Fin 2) : ℕ → Config R → Config R → Prop
  | zero (s) : Steps G p oracle tape 0 s s
  | succ {n s t u} : step G p oracle tape s = some t → Steps G p oracle tape n t u →
      Steps G p oracle tape (n + 1) s u

theorem Steps.run {N R n : ℕ} {G : Input N} [DecidableRel G.Adj] {p : Program R}
    {oracle : Query G → Bool} {tape : ℕ → Fin 2} {s t : Config R}
    (h : Steps G p oracle tape n s t) : run G p oracle tape n s = t := by
  induction h with
  | zero => rfl
  | succ hs ht ih => simpa [QueryRAM.run, hs] using ih

theorem step_bounded {N R : ℕ} (G : Input N) [DecidableRel G.Adj] (p : Program R)
    (oracle : Query G → Bool) (tape : ℕ → Fin 2) (s t : Config R)
    (B : ℕ) (hb : s.value.state.Bounded B) (hs : step G p oracle tape s = some t) :
    t.value.state.Bounded (B + 1) := by
  unfold step at hs
  cases hp : p[s.value.pc]? with
  | none => simp [hp] at hs
  | some i =>
    rw [hp] at hs
    cases i with
    | base i =>
      cases i with
      | flip r next => cases hs; exact RandomRAM.writeBit_bounded _ _ _ _ hb
      | pure i =>
        cases i with
        | halt => cases hs
        | action op next => cases hs; exact op.apply_bounded _ _ hb
        | jump next => cases hs; exact hb.mono (by omega)
        | branchZero r z nz => cases hs; exact hb.mono (by omega)
    | ask r u v next =>
      cases hq : decodeQuery G (s.value.state.regs u) (s.value.state.regs v) with
      | none => simp [hq] at hs
      | some q =>
        simp only [hq, Option.map_some, Option.some.injEq] at hs
        subst t
        exact RandomRAM.writeBit_bounded _ _ _ _ hb

def Instruction.LabelBound {R : ℕ} (L : ℕ) : Instruction R → Prop
  | .base i => i.LabelBound L
  | .ask _ _ _ next => next ≤ L

def Program.LabelBound {R : ℕ} (p : Program R) (L : ℕ) : Prop :=
  ∀ i ∈ p, i.LabelBound L

inductive WordInstruction (R w : ℕ) where
  | base : RandomRAM.WordInstruction R w → WordInstruction R w
  | ask : Fin R → Fin R → Fin R → RAM.Word w → WordInstruction R w
  deriving DecidableEq, Repr

def Instruction.toWords {R : ℕ} (w : ℕ) : Instruction R → WordInstruction R w
  | .base i => .base (i.toWords w)
  | .ask r u v next => .ask r u v (RAM.wordOfNat w next)

abbrev WordProgram (R w : ℕ) := List (WordInstruction R w)
abbrev WordConfig (R w : ℕ) := QueryRun (RAM.WordConfig R w)

def WordConfigRep {R w : ℕ} (s : Config R) (sw : WordConfig R w) : Prop :=
  RAM.WordConfigRep s.value sw.value ∧ sw.nextBit = s.nextBit ∧ sw.queries = s.queries

def wordStep {N R w : ℕ} (G : Input N) [DecidableRel G.Adj] (p : WordProgram R w)
    (oracle : Query G → Bool) (tape : ℕ → Fin 2) (s : WordConfig R w) : Option (WordConfig R w) :=
  match p[s.value.pc.val]? with
  | none => none
  | some (.base (.pure i)) => (RandomRAM.wordPureNext i s.value.state).map (fun t => {s with value := t})
  | some (.base (.flip r next)) => some ⟨⟨next, RandomRAM.wordWriteBit r (tape s.nextBit) s.value.state⟩, s.nextBit + 1, s.queries⟩
  | some (.ask r u v next) => (decodeQuery G (s.value.state.regs u).val (s.value.state.regs v).val).map (fun q =>
      ⟨⟨next, RandomRAM.wordWriteBit r (if oracle q then 1 else 0) s.value.state⟩, s.nextBit, s.queries + 1⟩)

def wordRun {N R w : ℕ} (G : Input N) [DecidableRel G.Adj] (p : WordProgram R w)
    (oracle : Query G → Bool) (tape : ℕ → Fin 2) : ℕ → WordConfig R w → WordConfig R w
  | 0, s => s
  | fuel + 1, s => match wordStep G p oracle tape s with
      | none => s
      | some t => wordRun G p oracle tape fuel t

theorem wordStep_simulation {N R w B L : ℕ} (G : Input N) [DecidableRel G.Adj] (p : Program R)
    (oracle : Query G → Bool) (tape : ℕ → Fin 2) (s t : Config R) (sw : WordConfig R w)
    (hp : p.LabelBound L) (hL : L < 2 ^ w) (hb : s.value.state.Bounded B) (hB : B + 1 < 2 ^ w)
    (hr : WordConfigRep s sw) (hs : step G p oracle tape s = some t) :
    ∃ tw, wordStep G (p.map (Instruction.toWords w)) oracle tape sw = some tw ∧ WordConfigRep t tw := by
  have hfetch : (p.map (Instruction.toWords w))[sw.value.pc.val]? =
      (p[s.value.pc]?).map (Instruction.toWords w) := by rw [List.getElem?_map, hr.1.1]
  unfold step at hs
  cases hpc : p[s.value.pc]? with
  | none => simp [hpc] at hs
  | some i =>
    rw [hpc] at hs
    have hl := hp i (List.mem_of_getElem? hpc)
    cases i with
    | base i =>
      cases i with
      | flip r next =>
        cases hs
        refine ⟨⟨⟨RAM.wordOfNat w next, RandomRAM.wordWriteBit r (tape s.nextBit) sw.value.state⟩,
          s.nextBit + 1, s.queries⟩, ?_, ?_⟩
        · simp [wordStep, hfetch, hpc, Instruction.toWords, RandomRAM.Instruction.toWords, hr.2.1, hr.2.2]
        · exact ⟨⟨RAM.wordOfNat_val _ _ (hl.trans_lt hL), RandomRAM.wordWriteBit_rep _ _ _ _ hr.1.2 (by omega)⟩, rfl, rfl⟩
      | pure i =>
        cases hn : RandomRAM.pureNext i s.value.state with
        | none => simp [hn] at hs
        | some mid =>
          simp only [hn, Option.map_some, Option.some.injEq] at hs
          subst t
          obtain ⟨mw, hm, hmr⟩ := RandomRAM.wordPureNext_rep i s.value.state mid sw.value.state hl hL hb hB hr.1.2 hn
          refine ⟨⟨mw, s.nextBit, s.queries⟩, ?_, hmr, rfl, rfl⟩
          simp [wordStep, hfetch, hpc, Instruction.toWords, RandomRAM.Instruction.toWords, hm, hr.2.1, hr.2.2]
    | ask r u v next =>
      cases hq : decodeQuery G (s.value.state.regs u) (s.value.state.regs v) with
      | none => simp [hq] at hs
      | some q =>
        simp only [hq, Option.map_some, Option.some.injEq] at hs
        subst t
        refine ⟨⟨⟨RAM.wordOfNat w next, RandomRAM.wordWriteBit r (if oracle q then 1 else 0) sw.value.state⟩,
          s.nextBit, s.queries + 1⟩, ?_, ?_⟩
        · simp [wordStep, hfetch, hpc, Instruction.toWords, hr.1.2.1, hq, hr.2.1, hr.2.2]
        · exact ⟨⟨RAM.wordOfNat_val _ _ (hl.trans_lt hL), RandomRAM.wordWriteBit_rep _ _ _ _ hr.1.2 (by omega)⟩, rfl, rfl⟩

inductive WordSteps {N R w : ℕ} (G : Input N) [DecidableRel G.Adj] (p : WordProgram R w)
    (oracle : Query G → Bool) (tape : ℕ → Fin 2) : ℕ → WordConfig R w → WordConfig R w → Prop
  | zero (s) : WordSteps G p oracle tape 0 s s
  | succ {n s t u} : wordStep G p oracle tape s = some t → WordSteps G p oracle tape n t u →
      WordSteps G p oracle tape (n + 1) s u

theorem WordSteps.run {N R w n : ℕ} {G : Input N} [DecidableRel G.Adj] {p : WordProgram R w}
    {oracle : Query G → Bool} {tape : ℕ → Fin 2} {s t : WordConfig R w}
    (h : WordSteps G p oracle tape n s t) : wordRun G p oracle tape n s = t := by
  induction h with
  | zero => rfl
  | succ hs ht ih => simpa [QueryRAM.wordRun, hs] using ih

theorem Steps.words {N R w n B L : ℕ} {G : Input N} [DecidableRel G.Adj] {p : Program R}
    {oracle : Query G → Bool} {tape : ℕ → Fin 2} {s t : Config R}
    (hs : Steps G p oracle tape n s t) (hp : p.LabelBound L) (hL : L < 2 ^ w)
    (hb : s.value.state.Bounded B) (hB : B + n < 2 ^ w)
    (sw : WordConfig R w) (hr : WordConfigRep s sw) :
    ∃ tw, WordSteps G (p.map (Instruction.toWords w)) oracle tape n sw tw ∧ WordConfigRep t tw := by
  induction hs generalizing B sw with
  | zero => exact ⟨sw, WordSteps.zero _, hr⟩
  | @succ n s mid t hstep hrest ih =>
    obtain ⟨mw, hm, hmr⟩ := wordStep_simulation G p oracle tape s mid sw hp hL hb (by omega) hr hstep
    obtain ⟨tw, ht, htr⟩ := ih (step_bounded G p oracle tape s mid B hb hstep)
      (by omega : B + 1 + n < 2 ^ w) mw hmr
    exact ⟨tw, WordSteps.succ hm ht, htr⟩

theorem Steps.trans {N R a b : ℕ} {G : Input N} [DecidableRel G.Adj] {p : Program R}
    {oracle : Query G → Bool} {tape : ℕ → Fin 2} {s t u : Config R}
    (ha : Steps G p oracle tape a s t) (hb : Steps G p oracle tape b t u) :
    Steps G p oracle tape (a + b) s u := by
  induction ha with
  | zero => simpa using hb
  | succ hs ht ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Steps.succ hs (ih hb)

/-- Projection halts at an ask, so a lifted execution cannot silently query. -/
def Instruction.erase {R : ℕ} : Instruction R → RandomRAM.Instruction R
  | .base i => i
  | .ask _ _ _ _ => .pure .halt

def erase {R : ℕ} (p : Program R) : RandomRAM.Program R := p.map Instruction.erase

theorem base_step {N R : ℕ} (G : Input N) [DecidableRel G.Adj] (p : Program R)
    (oracle : Query G → Bool) (tape : ℕ → Fin 2) (s t : RandomRAM.Config R) (queries : ℕ)
    (hs : RandomRAM.step (erase p) tape s = some t) :
    step G p oracle tape ⟨s.1, s.2, queries⟩ = some ⟨t.1, t.2, queries⟩ := by
  unfold RandomRAM.step erase at hs
  rw [List.getElem?_map] at hs
  cases hp : p[s.1.pc]? with
  | none => simp [hp] at hs
  | some i =>
    cases i with
    | ask r u v next => simp [hp, Instruction.erase, RandomRAM.pureNext] at hs
    | base i =>
      cases i with
      | flip r next =>
        simp only [hp, Option.map_some, Instruction.erase, Option.some.injEq] at hs
        subst t
        simp [step, hp]
      | pure i =>
        cases hn : RandomRAM.pureNext i s.1.state with
        | none => simp [hp, Instruction.erase, hn] at hs
        | some mid =>
          simp only [hp, Option.map_some, Instruction.erase, hn, Option.some.injEq] at hs
          subst t
          simp [step, hp, hn]

theorem base_steps {N R n : ℕ} (G : Input N) [DecidableRel G.Adj] (p : Program R)
    (oracle : Query G → Bool) {tape : ℕ → Fin 2} {s t : RandomRAM.Config R}
    (hs : RandomRAM.Steps (erase p) tape n s t) (queries : ℕ) :
    Steps G p oracle tape n ⟨s.1, s.2, queries⟩ ⟨t.1, t.2, queries⟩ := by
  induction hs with
  | zero => exact Steps.zero _
  | succ hs ht ih => exact Steps.succ (base_step G p oracle tape _ _ queries hs) ih

theorem program_embed_law {N R : ℕ} (G : Input N) [DecidableRel G.Adj] (p : RandomRAM.Program R)
    (fuel : ℕ) (s : RAM.Config R) (oracle : Query G → Bool) :
    (program G (embed p) fuel s).law oracle = (RandomRAM.program p fuel s).law := by
  rw [program_embed, QueryProgram.fromBits_law]

theorem program_embed_queries {N R : ℕ} (G : Input N) [DecidableRel G.Adj] (p : RandomRAM.Program R)
    (fuel : ℕ) (s : RAM.Config R) : (program G (embed p) fuel s).queryCount = 0 := by
  rw [program_embed, QueryProgram.fromBits_queries]



end GeneralizedSorting.QueryRAM

