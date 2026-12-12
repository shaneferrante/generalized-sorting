import OptimalSorting.OrdinarySequenceMachine
import OptimalSorting.StageCallRAM

namespace OptimalSorting.OrdinarySequenceMachine
open Model Incidences Finset FiniteProgram GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open CallTrace Polynomial
variable {n : ℕ} {G : Graph n}

theorem growth_polynomial : ∃ P : Polynomial ℕ, ∀ n, (3*n^2+2)*DrawWork.sampleLimit n ≤ P.eval n := by
  obtain ⟨U,hU⟩ := ScreenTime.stage_input 0
  refine ⟨(3*X^2+2)*U,?_⟩
  intro n
  simp only [eval_mul,Polynomial.eval_add,eval_X,eval_pow,eval_ofNat]
  apply Nat.mul_le_mul_left
  have hh := hU n; omega

theorem steps (caps : Polynomial ℕ) (stages : ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (a : Incidences.Array G)
    (hw : 0<a.width) (hn : 0<n) (_hm : a.edges.length≤n^2) (_hD : a.width≤n) (h : Hidden G) (bits : ℕ → Bool)
    (cap i asks : ℕ) (_hcap : cap≤caps.eval n) (s : Store 73) (_hs : StageCallMachine.Inputs a a.allSlots 0 0 cap s),
    let tape := SamplerWork.coinTape bits
    let v := result a hw hn cap i h tape stages
    Traces (runStages a.allSlots (Partial.ordinaryStages a hw hn) stages) h bits cap i v ∧ i≤v.next ∧
      v.cap≤cap+stages*((3*n^2+2)*DrawWork.sampleLimit n) ∧
      ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 (code stages) s i asks out v.next (asks+v.queries) c ∧
        c≤P.eval n ∧ Public a out ∧ Returned a v out := by
  induction stages with
  | zero =>
    refine ⟨C 9,?_⟩
    intro n G a hw hn hm hD h bits cap i asks hcap s hs
    have initRun : Exec (opsCode init) s (opsRun init s) 9 := opsCode_exec ..
    have spec := initial a cap s hs i
    exact ⟨@traces_pure _ _ _ _ _ _ _ _,le_rfl,by simp [result,CallTrace.pure],_,9,.base (.pure initRun i),
      (eval_C).ge,spec⟩
  | succ j ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨growth,hgrowth⟩ := growth_polynomial
    obtain ⟨B,hB⟩ := StageCallMachine.fuel_polynomial false (index j) (caps+C j*growth)
    refine ⟨A+B+C 10,?_⟩
    intro n G a hw hn hm hD h bits cap i asks hcap s hs
    let v := result a hw hn cap i h (SamplerWork.coinTape bits) j
    obtain ⟨hl,hi,hc,f,c,hf,hcost,hpub,hr⟩ := hA a hw hn hm hD h bits cap i asks hcap s hs
    obtain ⟨law,hv,hcap',out,k,ho,hk,hp,ret⟩ := advance_exec j a hw hn hm hD h bits _ cap i asks v hl hi f hpub hr
    have capOK : v.cap≤(caps+C j*growth).eval n := by
      simp only [Polynomial.eval_add,eval_mul,eval_C]
      exact hc.trans (Nat.add_le_add hcap (Nat.mul_le_mul_left j (hgrowth n)))
    have hbudget := hB n a.edges.length a.width 0 0 v.cap hm hD (Nat.zero_le _) (Nat.zero_le _) capOK
    refine ⟨@law,hi.trans hv,?_,out,_,BlockExec.seq hf ho,?_,hp,ret⟩
    · apply hcap'.trans
      rw [Nat.succ_mul j,← Nat.add_assoc]
      exact Nat.add_le_add_right hc _
    · simp only [Polynomial.eval_add,eval_C]; omega

/-- The three ordinary stages carry the surviving slot mask and the new rejection
allowance across calls. A failed selection skips later calls, and a rejected
integer draw immediately resumes rescue. -/
theorem three_stages (caps heapLimit : Polynomial ℕ) : ∃ fuel time : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (a : Incidences.Array G)
    (hw : 0<a.width) (hn : 0<n) (_hm : a.edges.length≤n^2) (_hD : a.width≤n) (h : Hidden G) (bits : ℕ → Bool)
    (cap i asks : ℕ) (_hcap : cap≤caps.eval n) (s : Store 73) (_hs : StageCallMachine.Inputs a a.allSlots 0 0 cap s)
    (heap : HeapState 73) (_rep : StoreRep heap s) (_hh : heap.heap.Bounded) (_hlen : heap.heap.length≤heapLimit.eval n),
    let tape := SamplerWork.coinTape bits
    let v := result a hw hn cap i h tape 3
    let r := (code 3).wordResult (Repair.graph G) 0 1 13 heap (fuel.eval n) (fun e => e.answer (Repair.hidden h)) tape i asks
    Traces (runStages a.allSlots (Partial.ordinaryStages a hw hn) 3) h bits cap i v ∧
      r.value.pc.val=(code 3).codeSize ∧ r.nextBit=v.next ∧ r.queries=asks+v.queries ∧
      RAM.weightedInstructionBudget (RAM.wordWidth ((code 3).compilationBound heap (fuel.eval n))) (8*fuel.eval n) ≤ time.eval n ∧
      r.value.state.readData v.cap (r.value.state.regs 1) = Data.unary v.cap ∧
      r.value.state.readData 1 (r.value.state.regs 2) = Data.bit v.value.isSome ∧
      ∀ x, v.value=some x → r.value.state.readData (2*a.edges.length+1) (r.value.state.regs 0)=encode a x := by
  obtain ⟨P,hP⟩ := steps caps 3
  refine ⟨P,8*P*(heapLimit+8*P+C ((code 3).codeSize+77)),?_⟩
  intro n G a hw hn hm hD h bits cap i asks hcap s hs heap rep hh hlen
  obtain ⟨law,_,_,out,c,ho,hc,_,ret⟩ := hP a hw hn hm hD h bits cap i asks hcap s hs
  obtain ⟨pc,hi,hq,g,hg,hr⟩ := ho.compile_words (by decide) heap rep hh _ hc
  have hb (b : Bool) : (Data.bit b).nodes≤1 := by cases b <;> decide
  refine ⟨@law,pc,hi,hq,?_,(representedWord_readData g out _ hg hr 1 _ (by rw [ret.cap,Data.unary_nodes])).trans ret.cap,
    (representedWord_readData g out _ hg hr 2 _ (ret.flag ▸ hb _)).trans ret.flag,?_⟩
  · simp only [eval_mul,Polynomial.eval_add,eval_C,eval_ofNat]
    unfold RAM.weightedInstructionBudget RAM.wordWidth
    apply Nat.mul_le_mul_left
    have hl := Nat.log2_le_self ((code 3).compilationBound heap (P.eval n))
    dsimp only [Block.compilationBound] at hl ⊢; omega
  · intro x hx
    have he := ret.output x hx
    exact (representedWord_readData g out _ hg hr 0 _ (he ▸ ScreenedPairMachine.encode_nodes a _)).trans he

end OptimalSorting.OrdinarySequenceMachine
