import OptimalSorting.StageCallMachine
import OptimalSorting.ScreenTime

namespace OptimalSorting.StageCallMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open StageParametersMachine Polynomial
variable {n : ℕ} {G : Graph n}

def wordResult (seed : Bool) (j : Fin 3) (h : Hidden G) (heap : HeapState 73) (m D q M cap : ℕ) (tape : ℕ → Fin 2) (i asks : ℕ) :=
  (code seed j).wordResult (Repair.graph G) 0 1 13 heap (budget seed j n m D q M cap) (fun e => e.answer (Repair.hidden h)) tape i asks

theorem word_refinement (seed : Bool) (j : Fin 3) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots)
    (hd : 0<a.width) (hp : (padding n a.width).Nonempty) (q M cap i asks : ℕ) (h : Hidden G) (bits : ℕ → Bool)
    (s : Store 73) (hs : Inputs a A q M cap s) (heap : HeapState 73) (rep : StoreRep heap s) (hh : heap.heap.Bounded) :
    let tape := SamplerWork.coinTape bits
    let v := result seed j a A ha hd hp q M cap i h tape
    let r := wordResult seed j h heap a.edges.length a.width q M cap tape i asks
    CallTrace.Traces (source seed j a A ha hd hp q M) h bits cap i v ∧
      r.value.pc.val=(code seed j).codeSize ∧ r.nextBit=v.next ∧ r.queries=asks+v.queries ∧
      r.value.state.readData v.cap (r.value.state.regs 1) = Data.unary v.cap ∧
      r.value.state.readData 1 (r.value.state.regs 2) = Data.bit v.value.isSome ∧
      ∀ x, v.value=some x → r.value.state.readData (2*a.edges.length+1) (r.value.state.regs 0)=SearchPassMachine.encode a x := by
  obtain ⟨law,_,out,c,ho,hc,h1,h2,h0⟩ := block_exec seed j a A ha hd hp q M cap i asks h bits s hs
  obtain ⟨pc,hi,hq,g,hg,hr⟩ := ho.compile_words (by decide) heap rep hh _ hc
  have hb (b : Bool) : (Data.bit b).nodes≤1 := by cases b <;> decide
  refine ⟨@law,pc,hi,hq,(representedWord_readData g out _ hg hr 1 _ (by rw [h1,Data.unary_nodes])).trans h1,
    (representedWord_readData g out _ hg hr 2 _ (h2 ▸ hb _)).trans h2,?_⟩
  intro x hx
  have he := h0 x hx
  exact (representedWord_readData g out _ hg hr 0 _ (he ▸ ScreenedPairMachine.encode_nodes a x)).trans he

theorem dimensions (seed : Bool) (n D q M e : ℕ) (hD : D≤n) (hM : M≤(2*(n+1))^7) :
    let t := rowThreshold seed D q
    let th := maskThreshold seed D M
    t≤n ∧ th≤n ∧ maskDraws n D th ≤ DrawWork.sampleLimit n ∧ screenDraws seed n M ≤ DrawWork.sampleLimit n ∧
      witnessDraws seed n D e ≤ DrawWork.sampleLimit n := by
  cases seed with
  | false =>
    simp only [rowThreshold,maskThreshold,screenDraws,witnessDraws,Bool.false_eq_true,if_false]
    have hh := DrawWork.input_limits hD (D/ordinaryDivisor) (denominator D e)
    have ht := (Nat.div_le_self D ordinaryDivisor).trans hD
    exact ⟨ht,ht,hh.2.2.1,hh.2.2.2.2.2,hh.2.2.2.1⟩
  | true =>
    have hh := DrawWork.input_limits hD (seedQuota D M) 1
    have hpow := Nat.pow_le_pow_left hM 2
    rw [← pow_mul] at hpow
    have hseed : seedDraws n M ≤ DrawWork.seedLimit n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) (DrawWork.L_upper n)
    have hsl : DrawWork.seedLimit n ≤ DrawWork.sampleLimit n := Nat.le_add_left ..
    exact ⟨(Nat.div_le_self ..).trans hD,(Nat.div_le_self ..).trans hD,hh.2.2.1,hseed.trans hsl,hh.2.2.2.2.1⟩

private theorem pair_cost (seed : Bool) (j : Fin 3) (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ n m D q M cap,
    m≤n^2 → D≤n → M≤(2*(n+1))^7 → cap≤caps.eval n →
    let t := rowThreshold seed D q
    let th := maskThreshold seed D M
    ScreenedPairMachine.budget seed n m D (maskDraws n D th) (screenDraws seed n M)
      (witnessDraws seed n D (exponent j)) t th cap ≤ P.eval n := by
  obtain ⟨P,hP⟩ := ScreenTime.pair_dimension_bound seed
  obtain ⟨U,hU⟩ := ScreenTime.stage_input caps
  refine ⟨P.comp U,?_⟩
  intro n m D q M cap hm hD hM hc
  have hu := hU n
  obtain ⟨ht,hth,hk,hscreen,hcount⟩ := dimensions seed n D q M (exponent j) hD hM
  rw [eval_comp]
  have hlim : DrawWork.sampleLimit n≤U.eval n := by omega
  exact hP _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (hk.trans hlim) (hscreen.trans hlim)
    (hcount.trans hlim) (ht.trans (by omega)) (hth.trans (by omega)) (by omega)

theorem fuel_polynomial (seed : Bool) (j : Fin 3) (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ n m D q M cap,
    m≤n^2 → D≤n → q≤(2*(n+1))^7 → M≤(2*(n+1))^7 → cap≤caps.eval n →
    budget seed j n m D q M cap ≤ P.eval n := by
  obtain ⟨S,hS⟩ := pair_cost seed j caps
  obtain ⟨A,hA⟩ := uniform_cost seed
  let U : Polynomial ℕ := X+C 131072+(2*(X+1))^7
  refine ⟨C 63+A.comp U+S,?_⟩
  intro n m D q M cap hm hD hq hM hcap
  have he : exponent j ≤ 98 := (Partial.rate_small j).trans (by decide)
  have u : U.eval n = n+131072+(2*(n+1))^7 := by simp [U]
  have ha := hA n D q M (exponent j) (U.eval n) (by omega) (by omega) (by omega) (by omega) he (by omega)
  have hs := hS n m D q M cap hm hD hM hcap
  simp only [eval_add,eval_comp,eval_C,budget]
  exact Nat.add_le_add (Nat.add_le_add_left ha _) hs

/-- The weighted running time includes deriving the integer parameters, drawing
and screening, and both searches. The bound holds on every tape. -/
theorem bit_time (seed : Bool) (j : Fin 3) (caps heapLimit : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ n m D q M cap (heap : HeapState 73),
    m≤n^2 → D≤n → q≤(2*(n+1))^7 → M≤(2*(n+1))^7 → cap≤caps.eval n → heap.heap.length≤heapLimit.eval n →
    let b := budget seed j n m D q M cap
    RAM.weightedInstructionBudget (RAM.wordWidth ((code seed j).compilationBound heap b)) (8*b) ≤ P.eval n := by
  obtain ⟨Q,hQ⟩ := fuel_polynomial seed j caps
  refine ⟨8*Q*(heapLimit+8*Q+C ((code seed j).codeSize+77)),?_⟩
  intro n m D q M cap heap hm hD hq hM hc hh
  let b := budget seed j n m D q M cap
  have hb := hQ n m D q M cap hm hD hq hM hc
  have hw : RAM.wordWidth ((code seed j).compilationBound heap b)+1≤heap.heap.length+8*b+((code seed j).codeSize+77) := by
    have hl := Nat.log2_le_self ((code seed j).compilationBound heap b)
    unfold RAM.wordWidth; dsimp only [Block.compilationBound] at hl ⊢; omega
  simp only [eval_mul,eval_add,eval_C,eval_ofNat]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 hb) (hw.trans (by dsimp only [b]; gcongr))

end OptimalSorting.StageCallMachine
