import OptimalSorting.OrdinaryPredictorMachine

namespace OptimalSorting.OrdinaryPredictorMachine
open Model Incidences Finset FiniteProgram SampleCount GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open CallTrace Polynomial
variable {n : ℕ} {G : Graph n}

def activeResult (F : Finset (Edge G)) (hn : 0<n) (hw : 0<F.card ⌈/⌉ n) (h : Hidden G) (bits : ℕ → Bool) (cap i : ℕ) :=
  let c := SampledCoarseMachine.trace F h (SamplerWork.coinTape bits) cap i
  c.bind (tail F hn hw h bits c.cap c.next)

structure Returned (v : Result (Output G)) (s : Store 75) : Prop where
  cap : s 1=Data.unary v.cap
  flag : s 2=Data.bit v.value.isSome
  output : ∀ x, v.value=some x → s 0=packet x

namespace WithSequence

def activeResult (seq : Sequence) (F : Finset (Edge G)) (hn : 0<n) (hw : 0<F.card ⌈/⌉ n)
    (h : Hidden G) (bits : ℕ → Bool) (cap i : ℕ) :=
  let c := SampledCoarseMachine.trace F h (SamplerWork.coinTape bits) cap i
  c.bind (tail seq F hn hw h bits c.cap c.next)

theorem active_exec (seq : Sequence) (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (F : Finset (Edge G))
    (_hF : F.Nonempty) (hn : 0<n) (hw : 0<F.card ⌈/⌉ n) (h : Hidden G) (bits : ℕ → Bool) (cap i asks : ℕ) (_hcap : cap≤caps.eval n)
    (s : Store 75) (_hin : s 74=SampledCoarseMachine.input (edgeList F) cap),
    let v := activeResult seq F hn hw h bits cap i
    Traces (((Partial.coarseDraw F _hF Partial.coarseDenominator).bind (continuation seq F hn hw)).map decode) h bits cap i (v.map decode) ∧ i≤v.next ∧
      ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 (active seq)
        s i asks out v.next (asks+v.queries) c ∧ c≤P.eval n ∧ Returned v out := by
  obtain ⟨C,hC⟩ := ScreenTime.coarse_fuel caps
  obtain ⟨A,hA⟩ := after_exec seq (caps+Polynomial.C (2^87)*X)
  refine ⟨C+A+10,?_⟩
  intro n G F hF hn hw h bits cap i asks hcap s hin
  let tape := SamplerWork.coinTape bits
  let d := VectorDraw.choices (edgeList F).length tape (CoarseCountMachine.count n) cap i
  let cv := SampledCoarseMachine.trace F h tape cap i
  let f := tail seq F hn hw h bits cv.cap cv.next
  let v := cv.bind f
  have adv : i≤cv.next := VectorDraw.next_ge ..
  have hlaw := @SampledCoarseMachine.traces _ _ F hF h bits cap i
  obtain ⟨b,c,hb,hc,b28,b29,b74,hout⟩ := train_exec F h tape cap i asks s hin
  have hcost := hC n F.card cap (Partial.edge_count F) hcap
  have ha : cv.cap≤(caps+Polynomial.C (2^87)*X).eval n := by
    have hh := VectorDraw.cap_bound (edgeList F).length tape (CoarseCountMachine.count n) cap i
    rw [CoarseCountMachine.count_eq] at hh
    simp only [Polynomial.eval_add,eval_mul,eval_C,eval_X]
    exact hh.trans (Nat.add_le_add_right hcap _)
  have certify (hr : Traces ((Partial.coarseDraw F hF Partial.coarseDenominator).bind (continuation seq F hn hw)) h bits cap i v) :
      Traces (((Partial.coarseDraw F hF Partial.coarseDenominator).bind (continuation seq F hn hw)).map decode) h bits cap i (v.map decode) := by
    exact @Traces.map _ _ _ _ _ _ _ _ _ _ hr decode
  change Traces _ h bits cap i (v.map decode) ∧ i≤v.next ∧ _
  cases hd : d.value with
  | none =>
    have hv : cv.value=none := by change d.value.map _=none; simp [hd]
    have law := @Traces.bind _ _ _ _ _ _ _ _ _ _ hlaw adv (continuation seq F hn hw) f (fun x hx => by change cv.value=some x at hx; simp [hv] at hx)
    have nil29 : b 29=.nil := by change b 29=Data.bit d.value.isSome at b29; simpa [hd,Data.bit] using b29
    let out := opsRun TrainingStagesMachine.fail b
    have op : Exec (opsCode TrainingStagesMachine.fail) b out 5 := opsCode_exec ..
    have hex := BlockExec.seq hb (BlockExec.branch_nil (b:=afterTraining seq) nil29 (.base (.pure op _)))
    refine ⟨@certify law,?_,out,1+c+(1+5),?_,?_,?_⟩
    · simpa only [v,Result.bind,hv] using adv
    · change BlockExec _ _ _ _ _ _ _ _ _ _ out v.next (asks+v.queries) _
      change BlockExec _ _ _ _ _ _ _ _ _ _ out d.next (asks+(if d.value.isSome then _ else 0)) _ at hex
      have hq : cv.queries=0 := by change (d.value.map _).getD 0=0; simp [hd]
      simpa only [v,Result.bind,hv,hd,Option.isSome_none,Bool.false_eq_true,if_false,hq] using hex
    · simp only [Polynomial.eval_add,eval_ofNat]; omega
    · change Returned v out
      exact ⟨by simpa only [v,Result.bind,hv] using b28,by simp [v,Result.bind,hv,out,TrainingStagesMachine.fail,opsRun,Op.apply,Data.bit],
        by simp [v,Result.bind,hv]⟩
  | some w =>
    let xs := SampledCoarseMachine.ordering F h w
    have hv : cv.value=some xs := by change d.value.map _=some xs; rw [hd]; rfl
    have hq : cv.queries=CoarseCountMachine.count n := by change (d.value.map _).getD 0=_; rw [hd]; rfl
    obtain ⟨b18,b15,b17,b11,b23⟩ := hout w hd
    obtain ⟨laws,hi,out,k,ho,hk,h1,h2,h0⟩ := hA F hn hw h bits w cap cv.cap cv.next (asks+cv.queries) ha b
      (b74.trans hin) b11 b15 b18 b17 b28 b23
    have law := @Traces.bind _ _ _ _ _ _ _ _ _ _ hlaw adv (continuation seq F hn hw) f (fun x hx => by
      obtain rfl := Option.some.inj (hv.symm.trans hx)
      exact ⟨@laws,hi⟩)
    have ok29 : b 29=Data.bit true := by change b 29=Data.bit d.value.isSome at b29; simpa [hd] using b29
    have htrain : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 train s i asks b cv.next (asks+cv.queries) c := by
      rw [hq]; change BlockExec _ _ _ _ _ _ _ _ _ _ _ d.next (asks+(if d.value.isSome then _ else 0)) _ at hb
      simpa only [hd,Option.isSome_some,if_true] using hb
    refine ⟨@certify law,?_,out,1+c+(1+k),?_,?_,?_⟩
    · simpa only [v,Result.bind,hv] using adv.trans hi
    · change BlockExec _ _ _ _ _ _ _ _ _ _ out v.next (asks+v.queries) _
      simpa only [v,Result.bind,hv,Nat.add_assoc] using BlockExec.seq htrain (BlockExec.branch_pair (a:=.base (.pure (opsCode TrainingStagesMachine.fail))) ok29 ho)
    · simp only [Polynomial.eval_add,eval_ofNat]; omega
    · change Returned v out
      exact ⟨by simpa only [v,Result.bind,hv] using h1,by simpa only [v,Result.bind,hv] using h2,
        by simpa only [v,Result.bind,hv] using h0⟩

end WithSequence

theorem active_exec (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (F : Finset (Edge G))
    (_hF : F.Nonempty) (hn : 0<n) (hw : 0<F.card ⌈/⌉ n) (h : Hidden G) (bits : ℕ → Bool) (cap i asks : ℕ) (_hcap : cap≤caps.eval n)
    (s : Store 75) (_hin : s 74=SampledCoarseMachine.input (edgeList F) cap),
    let v := activeResult F hn hw h bits cap i
    Traces (Partial.predictor F Partial.coarseDenominator) h bits cap i (v.map decode) ∧ i≤v.next ∧
      ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 active
        s i asks out v.next (asks+v.queries) c ∧ c≤P.eval n ∧ Returned v out := by
  obtain ⟨P,works⟩ := WithSequence.active_exec three caps
  refine ⟨P,?_⟩
  intro n G F hF hn hw h bits cap i asks hc s hs
  rw [program_eq F hF hn hw]
  exact works F hF hn hw h bits cap i asks hc s hs

end OptimalSorting.OrdinaryPredictorMachine
