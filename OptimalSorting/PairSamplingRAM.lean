import OptimalSorting.SeedDraw

namespace OptimalSorting.PairSampling
open Model Incidences SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine RandomRAM
open SamplerPairMachine PairDrawMachine FiniteProgram
variable {n : ℕ} {G : Graph n} {α δ γ : Type}

/-- The same fixed block serves the ordinary and seeded call. The public
length of a seeded screen tape includes its anchor. -/
def sampler : Block 49 := join (columnBlock false true)
  (join (join (columnBlock false false) witnessBlock) (join (columnBlock true false) witnessBlock))

def costBound (n m D k l N : ℕ) : ℕ → ℕ :=
  let passCost := joinCost (columnCost n m D k) (witnessCost n D N) (m*k)
  let pairCost := joinCost passCost passCost (m*k+N)
  joinCost (columnCost n m D l) pairCost (m*l)

theorem ordinary_machine (a : Incidences.Array G) (R : Finset ℕ) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N : ℕ) :
    (ordinary a R hd hp k l N).machine = sampler ∧
      (ordinary a R hd hp k l N).cost = costBound n a.edges.length a.width k l N := ⟨rfl,rfl⟩

theorem seeded_machine (a : Incidences.Array G) (R : Finset ℕ) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N : ℕ) :
    (SeedDraw.seeded a R hd hp k l N).machine = sampler ∧
      (SeedDraw.seeded a R hd hp k l N).cost = costBound n a.edges.length a.width k (l+1) N := ⟨rfl,rfl⟩

def wordResult (heap : HeapState 49) (n m D k l N cap : ℕ) (tape : ℕ → Fin 2) (i : ℕ) :=
  sampler.wordResult heap (costBound n m D k l N cap) tape i

/-- The payload pointer contains the screen family, then the mask family and
witness vector for each of the two passes. The cursor and cap are physical
machine outputs on both success and rescue. -/
theorem word_refinement (b : Component G α δ) (args : Store 49) (ok : Checked b args)
    (h : Hidden G) (bits : ℕ → Bool) (rescue : Model.Program G γ) (finish : δ → FiniteProgram G γ)
    (cap i : ℕ) (s : Store 49) (hctx : Context args s) (hcap : s 1 = Data.unary cap)
    (heap : HeapState 49) (hs : StoreRep heap s) (hh : heap.heap.Bounded) :
    let r := b.machine.wordResult heap (b.cost cap) (SamplerWork.coinTape bits) i
    let z := Model.run h bits (FairCompiler.compile rescue (b.program.bind finish) cap) i
    let allowance := (r.1.state.readData (cap+b.draws) (r.1.state.regs 1)).nodes
    let success := r.1.state.readData 1 (r.1.state.regs 2)
    r.1.pc.val = b.machine.codeSize ∧ i ≤ r.2 ∧ allowance ≤ cap+b.draws ∧
      ((success = Data.bit false ∧
        let next := Model.run h bits rescue r.2
        z = ⟨next.value,next.queries,r.2-i+next.bits⟩) ∨
       (success = Data.bit true ∧ ∃ w : α,
         r.1.state.readData b.outputSize (r.1.state.regs 0) = b.encode w ∧
         let next := Model.run h bits (FairCompiler.compile rescue (finish (b.interpret w)) allowance) r.2
         z = ⟨next.value,next.queries,r.2-i+next.bits⟩)) := by
  let tape := SamplerWork.coinTape bits
  let v := b.path tape cap i
  obtain ⟨d,c,hd,hc,_,_,hd1,hd2,hd0⟩ := ok.physical tape cap i s hctx hcap
  obtain ⟨hp,hi,out,hw,hr⟩ := hd.compile_words heap hs hh _ hc
  have hle := ok.cap tape cap i
  have h1 := QueryRAM.representedWord_readData out d _ hw hr 1 (cap+b.draws)
    (by rw [hd1,Data.unary_nodes]; exact hle)
  have hbit (flag : Bool) : (Data.bit flag).nodes ≤ 1 := by cases flag <;> decide
  have h2 := QueryRAM.representedWord_readData out d _ hw hr 2 1 (hd2 ▸ hbit _)
  let r := b.machine.wordResult heap (b.cost cap) (SamplerWork.coinTape bits) i
  have hw1 : r.1.state.readData (cap+b.draws) (r.1.state.regs 1) = Data.unary v.cap := h1.trans hd1
  have hw2 : r.1.state.readData 1 (r.1.state.regs 2) = Data.bit v.value.isSome := h2.trans hd2
  have hz := ok.agrees h bits rescue finish cap i
  dsimp only at hz ⊢
  rw [hp,hi,hw1,hw2,Data.unary_nodes,hz]
  refine ⟨rfl,ok.advances tape cap i,hle,?_⟩
  cases hv : v.value with
  | none => exact Or.inl ⟨rfl,rfl⟩
  | some w =>
    have he := hd0 w hv
    exact Or.inr ⟨rfl,w,(QueryRAM.representedWord_readData out d _ hw hr 0 _ (he ▸ ok.output w)).trans he,rfl⟩

theorem weighted_budget (heap : HeapState 49) (n m D k l N cap : ℕ) :
    let b := costBound n m D k l N cap
    RAM.weightedInstructionBudget (RAM.wordWidth (sampler.compilationBound heap b)) (7*b) ≤
      7*b*(heap.heap.length+7*b+sampler.codeSize+53) := by
  dsimp only; unfold RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul_left
  have hh := Nat.log2_le_self (sampler.compilationBound heap (costBound n m D k l N cap))
  dsimp only [Block.compilationBound] at hh ⊢
  omega

end OptimalSorting.PairSampling
