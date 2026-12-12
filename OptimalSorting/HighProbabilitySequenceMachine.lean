import OptimalSorting.HighProbabilityStageMachine
import OptimalSorting.OrdinarySequenceRAM

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

namespace OptimalSorting.HighProbability.SequenceMachine
open Model Incidences Finset FiniteProgram GeneralizedSorting Machine QueryRAM Polynomial CallTrace
open OrdinarySequenceMachine (Value Public Returned pad init initial nextWith advanceWith)
open StageMachine (rate parameters)
variable {n : ℕ} {G : Graph n}

def result (low : Bool) (a : Incidences.Array G) (hw : 0<a.width) (hn : 0<n) (cap i : ℕ)
    (h : Hidden G) (tape : ℕ → Fin 2) : ℕ → Result (Value a)
  | 0 => CallTrace.pure (some ⟨a.allSlots,Subset.refl _⟩) cap i
  | j+1 =>
    let v := result low a hw hn cap i h tape j
    v.bind (nextWith (parameters low j) a hw hn v.cap v.next h tape)

def code (low : Bool) : ℕ → Block 73
  | 0 => .base (.pure (opsCode init))
  | j+1 => .seq (code low j) (advanceWith (parameters low j))

private theorem stage_sum {a b c k d : ℕ} (ha : c≤a) (hk : k≤9+d) (hb : d≤b) : 1+c+k≤a+b+10 := by omega

private theorem cap_sum {v z cap j g : ℕ} (first : v≤cap+j*g) (last : z≤v+g) :
    z≤cap+(j+1)*g := by rw [Nat.succ_mul j]; omega

/-- Every adaptive stage receives the actual remaining slot mask, including
after a cap failure or an exhausted fair sampler. -/
theorem steps (low : Bool) (caps : Polynomial ℕ) (stages : ℕ) : ∃ P : Polynomial ℕ,
    ∀ {n : ℕ} {G : Graph n} (a : Incidences.Array G) (hw : 0<a.width) (hn : 0<n)
      (_hm : a.edges.length≤n^2) (_hd : a.width≤n) (h : Hidden G) (bits : ℕ → Bool)
      (cap i asks : ℕ) (_hc : cap≤caps.eval n) (s : Store 73) (_hs : StageCallMachine.Inputs a a.allSlots 0 0 cap s),
    let tape := SamplerWork.coinTape bits
    let v := result low a hw hn cap i h tape stages
    Traces (runStages a.allSlots (rateStages a hw hn (rate low n a.width)) stages) h bits cap i v ∧ i≤v.next ∧
      v.cap≤cap+stages*((3*n^2+2)*DrawWork.sampleLimit n) ∧
      ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 (code low stages) s i asks
        out v.next (asks+v.queries) c ∧ c≤P.eval n ∧ Public a out ∧ Returned a v out := by
  induction stages with
  | zero =>
    refine ⟨C 9,?_⟩
    intro n G a hw hn hm hd h bits cap i asks hc s hs
    have he : Exec (opsCode init) s (opsRun init s) 9 := opsCode_exec ..
    exact ⟨@traces_pure _ _ _ _ _ _ _ _,le_rfl,by simp [result,CallTrace.pure],_,9,.base (.pure he _),
      eval_C.ge,initial a cap s hs i⟩
  | succ j ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨growth,hgrowth⟩ := OrdinarySequenceMachine.growth_polynomial
    obtain ⟨B,hB⟩ := StageMachine.stage_fuel low j (caps+C j*growth)
    refine ⟨A+B+10,?_⟩
    intro n G a hw hn hm hd h bits cap i asks hc s hs
    let v := result low a hw hn cap i h (SamplerWork.coinTape bits) j
    obtain ⟨law,adv,used,f,c,he,price,pub,ret⟩ := hA a hw hn hm hd h bits cap i asks hc s hs
    obtain ⟨combined,advance,more,out,k,after,cost,opub,oret⟩ := OrdinarySequenceMachine.advance_with_exec
      (parameters low j) j a hw hn h bits _ cap i asks v law adv f pub ret (rateStages a hw hn (rate low n a.width))
      (StageMachine.source_eq low j a hw hn) (fun U c i => StageMachine.cap_bound low j a hw hn U c i h (SamplerWork.coinTape bits) hm hd)
    have capOK : v.cap≤(caps+C j*growth).eval n := by
      simp only [Polynomial.eval_add,eval_mul,eval_C]
      exact used.trans (Nat.add_le_add hc (Nat.mul_le_mul_left _ (hgrowth n)))
    have budget := hB n a.edges.length a.width v.cap hm hd capOK
    refine ⟨@combined,adv.trans advance,?_,out,_,.seq he after,?_,opub,oret⟩
    · exact cap_sum (j:=j) (g:=(3*n^2+2)*DrawWork.sampleLimit n) used more
    · simp only [Polynomial.eval_add,eval_ofNat]; exact stage_sum price cost budget

end OptimalSorting.HighProbability.SequenceMachine
