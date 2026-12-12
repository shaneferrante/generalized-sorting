import OptimalSorting.FirstWitnessMachine

namespace OptimalSorting.FirstWitnessMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine PairDrawMachine PairSampling SamplerPairMachine SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

def length : Bool → ℕ → ℕ
  | false,l => l
  | true,l => l+1

def screenBlock : Bool → Block 49
  | false => OrdinaryPrefixMachine.block
  | true => SeedPrefixMachine.block

def screenBudget (n m D k l N t cap : ℕ) : Bool → ℕ
  | false => OrdinaryPrefixMachine.budget n m D k l N t cap
  | true => SeedPrefixMachine.budget n m D k l N cap

def budget (seed : Bool) (n m D k l N t threshold cap : ℕ) :=
  screenBudget n m D k l N t cap seed + WitnessFilterMachine.passBudget n m D threshold k N + 32

def path (a : Incidences.Array G) (A : Finset ℕ) (hd : 0<a.width) (hp : (padding n a.width).Nonempty)
    (k l N : ℕ) (seed : Bool) (tape : ℕ → Fin 2) : SamplerProduct.Step (Draws a A k (length seed l) N) :=
  match seed with
  | false => (ordinary a A hd hp k l N).path tape
  | true => (SeedDraw.seeded a A hd hp k l N).path tape

def screen (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (t k l N : ℕ) (h : Hidden G) (seed : Bool) : Draws a A k (length seed l) N → Model.Run (Finset ℕ) :=
  match seed with
  | false => fun w => Model.run h (fun _ => false) (OrdinaryPrefixMachine.screen a A ha hd t l w.1) 0
  | true => fun w => Model.run h (fun _ => false) (SeedPrefixMachine.screen a A ha hd t l w.1) 0

theorem screen_sub (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (t k l N : ℕ) (h : Hidden G) (seed : Bool) (w : Draws a A k (length seed l) N) :
    (screen a A ha hd t k l N h seed w).value ⊆ A := by
  cases seed with
  | false =>
    dsimp only [screen,OrdinaryPrefixMachine.screen]
    rw [(a.ordinaryScreen_run h (fun _ => false) 0 A ha (2*t) t _).1]
    exact filter_subset ..
  | true =>
    dsimp only [screen,SeedPrefixMachine.screen]
    rw [(a.seedScreen_run h (fun _ => false) 0 A ha (2*t) _).1]
    exact filter_subset ..

set_option maxRecDepth 100000 in
theorem screen_writes (seed : Bool) : ∀ j : Fin 49, 38 ≤ j.val → j.val < 48 → j ∉ (screenBlock seed).writes := by
  cases seed <;> decide

theorem screen_exec (seed : Bool) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N t threshold cap i q : ℕ)
    (hthreshold : seed = false → threshold=t) (h : Hidden G) (tape : ℕ → Fin 2) (s args : Store 49)
    (hin : Args a A k (length seed l) N args) (hctx : Context args s) (hcap : s 1 = Data.unary cap)
    (ht : args 46 = Data.unary threshold) (harcs : args 47 = SplitMachine.arcs a) :
    let v := path a A hd hp k l N seed tape cap i
    let scr := screen a A ha hd t k l N h seed
    ∃ f c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 (screenBlock seed)
      s i q f v.next (q+(v.value.map fun w => (scr w).queries).getD 0) c ∧ c ≤ screenBudget n a.edges.length a.width k l N t cap seed ∧
      f 1 = Data.unary v.cap ∧ f 2 = Data.bit v.value.isSome ∧ ∀ w, v.value = some w → f 0 = packet a A (scr w).value hd hp w := by
  cases seed with
  | false =>
      exact OrdinaryPrefixMachine.block_exec a A ha hd hp k l N t cap i q h tape s args hin hctx hcap (hthreshold rfl ▸ ht) harcs
  | true => exact SeedPrefixMachine.block_exec a A ha hd hp k l N t cap i q h tape s args hin hctx hcap harcs

theorem block_exec (seed : Bool) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N t threshold cap i q : ℕ)
    (hthreshold : seed = false → threshold=t) (h : Hidden G) (tape : ℕ → Fin 2) (s args : Store 49)
    (hin : Args a A k (length seed l) N args) (hctx : Context args s) (hcap : s 1 = Data.unary cap)
    (ht : args 46 = Data.unary threshold) (harcs : args 47 = SplitMachine.arcs a) :
    let v := path a A hd hp k l N seed tape cap i
    let scr := screen a A ha hd t k l N h seed
    let sub := screen_sub a A ha hd t k l N h seed
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 (append (screenBlock seed))
      s i q out v.next (q+(v.value.map (totalCost a A ha hd (2*t) scr sub h)).getD 0) c ∧
      c ≤ budget seed n a.edges.length a.width k l N t threshold cap ∧ out 1 = Data.unary v.cap ∧ out 2 = Data.bit v.value.isSome ∧
      ∀ w, v.value = some w → out 0 = output a A (scr w).value ((sub w).trans ha) hd hp (2*t) threshold w h := by
  let v := path a A hd hp k l N seed tape cap i
  let scr := screen a A ha hd t k l N h seed
  obtain ⟨f,c,he,hc,h1,h2,h0⟩ := screen_exec seed a A ha hd hp k l N t threshold cap i q hthreshold h tape s args hin hctx hcap ht harcs
  have hf : Context args f := fun j h1 h2 => (he.frame j (screen_writes seed j h1 h2)).trans (hctx j h1 h2)
  obtain ⟨out,u,ho,hu,h1,h2,h0⟩ := append_exec a A ha hd hp k (length seed l) N (2*t) threshold v.cap scr
    (screen_sub a A ha hd t k l N h seed) v.value (screenBlock seed) s f args hin hf ht harcs h tape i v.next q c he h1 h2 h0
  exact ⟨out,u,ho,by unfold budget; omega,h1,h2,h0⟩

end OptimalSorting.FirstWitnessMachine
