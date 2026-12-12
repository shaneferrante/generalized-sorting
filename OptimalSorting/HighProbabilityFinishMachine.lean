import OptimalSorting.HighProbabilitySequenceMachine
import OptimalSorting.PartialPredictorRAM

/-! The complete low- and middle-density candidates on their physical edge
lists. The same coarse training and output routines also serve the original
three-stage predictor. -/
namespace OptimalSorting.HighProbability.FinishMachine
open Model Incidences FiniteProgram GeneralizedSorting Machine QueryRAM CallTrace Polynomial
open OrdinaryPredictorMachine (Sequence Output decode Returned packet)
variable {n : ℕ} {G : Graph n}

def length (low : Bool) : ℕ := if low then 2 else 4
def stages (low : Bool) : Sequence where
  stages := length low
  block := SequenceMachine.code low (length low)
  source a hw hn := runStages a.allSlots (rateStages a hw hn (StageMachine.rate low _ a.width)) (length low)
  trace a hw hn cap i h tape := SequenceMachine.result low a hw hn cap i h tape (length low)
  steps caps := SequenceMachine.steps low caps (length low)

def candidate (low : Bool) (F : Finset (Edge G)) :=
  if low then lowCandidate F else middleCandidate F

def result (low : Bool) (F : Finset (Edge G)) (h : Hidden G) (bits : ℕ → Bool) (cap i : ℕ) :=
  OrdinaryPredictorMachine.WithSequence.result (stages low) F h bits cap i

def code (low : Bool) := OrdinaryPredictorMachine.WithSequence.code (stages low)

theorem source_eq (low : Bool) (F : Finset (Edge G)) :
    OrdinaryPredictorMachine.WithSequence.source (stages low) F=candidate low F := by
  let rate := StageMachine.rate low n (F.card ⌈/⌉ n)
  have cand : candidate low F=ratePredictor F rate (length low) := by cases low <;> rfl
  rw [cand]
  by_cases hF : F.Nonempty
  · obtain ⟨hn,hw⟩ := OrdinaryPredictorMachine.positive F hF
    simp only [OrdinaryPredictorMachine.WithSequence.source,ratePredictor,dif_pos hF,dif_pos hn,dif_pos hw,
      FiniteProgram.map]
    rw [ColumnDraw.bind_assoc]
    congr 1; funext xs
    simp only [OrdinaryPredictorMachine.WithSequence.continuation,FiniteProgram.map,stages]
    rw [ColumnDraw.bind_assoc]
    rfl
  · simp only [OrdinaryPredictorMachine.WithSequence.source,ratePredictor,dif_neg hF]; rfl

/-- Starting with the public list, including an empty list, the machine returns
the surviving edges and the order used to predict directions. -/
theorem code_exec (low : Bool) (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n}
    (F : Finset (Edge G)) (h : Hidden G) (bits : ℕ → Bool) (cap i asks : ℕ)
    (_hc : cap≤caps.eval n) (s : Store 75) (_hs : s 74=SampledCoarseMachine.input (edgeList F) cap),
    let z := result low F h bits cap i
    Traces (candidate low F) h bits cap i (z.map decode) ∧ i≤z.next ∧
      ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits)
        0 1 13 (code low) s i asks out z.next (asks+z.queries) c ∧ c≤P.eval n ∧ Returned z out := by
  obtain ⟨P,hP⟩ := OrdinaryPredictorMachine.WithSequence.code_exec (stages low) caps
  refine ⟨P,?_⟩; intro n G F h bits cap i asks hc s hs
  rw [← source_eq]
  exact hP F h bits cap i asks hc s hs

/-- Bounded-word refinement includes training, building the split, all witness
draws and comparisons, and construction of the physical result list. -/
theorem candidate_words (low : Bool) (caps H : Polynomial ℕ) : ∃ P T : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n}
    (F : Finset (Edge G)) (h : Hidden G) (bits : ℕ → Bool) (cap i asks : ℕ)
    (s : Store 75) (heap : HeapState 75), cap≤caps.eval n → s 74=SampledCoarseMachine.input (edgeList F) cap →
    StoreRep heap s → heap.heap.Bounded → heap.heap.length≤H.eval n →
    let z := result low F h bits cap i
    let w := (code low).wordResult (Repair.graph G) 0 1 13 heap (P.eval n)
      (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) i asks
    Traces (candidate low F) h bits cap i (z.map decode) ∧ w.value.pc.val=(code low).codeSize ∧
      w.nextBit=z.next ∧ w.queries=asks+z.queries ∧
      w.value.state.readData z.cap (w.value.state.regs 1)=Data.unary z.cap ∧
      w.value.state.readData 1 (w.value.state.regs 2)=Data.bit z.value.isSome ∧
      (∀ x, z.value=some x → w.value.state.readData (packet x).nodes (w.value.state.regs 0)=packet x) ∧
      RAM.weightedInstructionBudget (RAM.wordWidth ((code low).compilationBound heap (P.eval n))) (8*P.eval n)≤T.eval n := by
  obtain ⟨P,works⟩ := code_exec low caps
  refine ⟨P,8*P*(H+8*P+C ((code low).codeSize+79)),?_⟩
  intro n G F h bits cap i asks s heap hc hs rep bounded hh z w
  obtain ⟨law,_,out,c,he,price,ret⟩ := works F h bits cap i asks hc s hs
  obtain ⟨pc,cursor,queries,u,ur,us⟩ := he.compile_words (by decide) heap rep bounded _ price
  have small (b : Bool) : (Data.bit b).nodes≤1 := by cases b <;> decide
  refine ⟨@law,pc,cursor,queries,(representedWord_readData u out _ ur us 1 _ (by rw [ret.cap,Data.unary_nodes])).trans ret.cap,
    (representedWord_readData u out _ ur us 2 1 (ret.flag ▸ small _)).trans ret.flag,?_,?_⟩
  · intro x hx; have v := ret.output x hx
    exact (representedWord_readData u out _ ur us 0 _ (v ▸ le_rfl)).trans v
  · have width : RAM.wordWidth ((code low).compilationBound heap (P.eval n))+1≤heap.heap.length+8*P.eval n+((code low).codeSize+79) := by
      have bound := Nat.log2_le_self ((code low).compilationBound heap (P.eval n)); unfold RAM.wordWidth
      dsimp only [Block.compilationBound] at bound ⊢; omega
    simp only [Polynomial.eval_add,eval_mul,eval_ofNat,eval_C]; exact Nat.mul_le_mul_left _ (width.trans (by gcongr))

end OptimalSorting.HighProbability.FinishMachine
