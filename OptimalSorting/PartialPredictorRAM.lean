import OptimalSorting.OrdinaryPredictorRAM

namespace OptimalSorting.OrdinaryPredictorMachine
open Model Incidences Finset SampleCount GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open CallTrace Polynomial
variable {n : ℕ} {G : Graph n}

def unpack : List (Op 75) := [.right 25 74,.right 25 25]
def empty : List (Op 75) := [.right 1 74,.left 1 1,.clear 0,.pair 0 0 0,.clear 2,.pair 2 2 2]
def code : Block 75 := .seq (.base (.pure (opsCode unpack))) (.branch 25 (.base (.pure (opsCode empty))) active)

theorem positive (F : Finset (Edge G)) (hF : F.Nonempty) : 0<n ∧ 0<F.card ⌈/⌉ n := by
  have hc := hF.card_pos
  have he := Partial.edge_count F
  have hn : 0<n := by
    by_contra! hz
    have hh : n^2=0 := by simp [show n=0 by omega]
    omega
  refine ⟨hn,?_⟩
  by_contra! hd
  have hh := (Partial.density_bounds F hn).1
  rw [show F.card ⌈/⌉ n=0 by omega,Nat.mul_zero] at hh; omega

def result (F : Finset (Edge G)) (h : Hidden G) (bits : ℕ → Bool) (cap i : ℕ) :=
  if hF : F.Nonempty then activeResult F (positive F hF).1 (positive F hF).2 h bits cap i
  else CallTrace.pure (F,[]) cap i

namespace WithSequence

def code (seq : Sequence) : Block 75 := .seq (.base (.pure (opsCode unpack)))
  (.branch 25 (.base (.pure (opsCode empty))) (active seq))

def result (seq : Sequence) (F : Finset (Edge G)) (h : Hidden G) (bits : ℕ → Bool) (cap i : ℕ) :=
  if hF : F.Nonempty then activeResult seq F (positive F hF).1 (positive F hF).2 h bits cap i
  else CallTrace.pure (F,[]) cap i

def source (seq : Sequence) (F : Finset (Edge G)) :=
  if hF : F.Nonempty then ((Partial.coarseDraw F hF Partial.coarseDenominator).bind
    (continuation seq F (positive F hF).1 (positive F hF).2)).map decode
  else .done (decode (F,[]))

theorem code_exec (seq : Sequence) (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (F : Finset (Edge G))
    (h : Hidden G) (bits : ℕ → Bool) (cap i asks : ℕ) (_hcap : cap≤caps.eval n)
    (s : Store 75) (_hin : s 74=SampledCoarseMachine.input (edgeList F) cap),
    let v := result seq F h bits cap i
    Traces (source seq F) h bits cap i (v.map decode) ∧ i≤v.next ∧
      ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 (code seq)
        s i asks out v.next (asks+v.queries) c ∧ c≤P.eval n ∧ Returned v out := by
  obtain ⟨P,hP⟩ := active_exec seq caps
  refine ⟨P+20,?_⟩
  intro n G F h bits cap i asks hc s hin
  let d := opsRun unpack s
  have hd : Exec (opsCode unpack) s d 5 := opsCode_exec ..
  have d25 : d 25=QueryListMachine.inputList (edgeList F) := by simp [d,unpack,opsRun,Op.apply,hin,SampledCoarseMachine.input,Data.right]
  by_cases hF : F.Nonempty
  · simp only [result,source,dif_pos hF]
    obtain ⟨law,hi,out,c,ho,hc',hr⟩ := hP F hF (positive F hF).1 (positive F hF).2 h bits cap i asks hc d hin
    have hlen := edgeList_length F
    obtain ⟨e,es,hxs⟩ := List.exists_cons_of_ne_nil (show edgeList F ≠ [] by intro eq; rw [eq] at hlen; have := hF.card_pos; simp_all)
    have hpair : d 25 = Data.pair (OrderArcMachine.edgeData e) (QueryListMachine.inputList es) := by
      rw [d25,hxs]; rfl
    exact ⟨@law,hi,out,_,BlockExec.seq (.base (.pure hd i)) (BlockExec.branch_pair hpair ho),
      by simp only [eval_add,eval_ofNat]; omega,hr⟩
  · simp only [result,dif_neg hF]
    have hn := not_nonempty_iff_eq_empty.mp hF
    have hxs : edgeList F=[] := List.length_eq_zero_iff.mp (by rw [edgeList_length,hn,card_empty])
    have nil25 : d 25=.nil := d25.trans (hxs ▸ rfl)
    let out := opsRun empty d
    have he : Exec (opsCode empty) d out 13 := opsCode_exec ..
    have pred : source seq F = .done (decode (F,[])) := by
      simp only [source,dif_neg hF]
    rw [pred]
    refine ⟨@traces_pure _ _ _ _ _ _ _ _,le_rfl,out,_,BlockExec.seq (.base (.pure hd i)) (BlockExec.branch_nil nil25 (.base (.pure he i))),
      by simp only [eval_add,eval_ofNat]; omega,?_⟩
    refine ⟨?_,rfl,?_⟩
    · simp [out,empty,opsRun,Op.apply,d,unpack,hin,SampledCoarseMachine.input,Data.left,Data.right,CallTrace.pure]
    · rintro _ ⟨⟩; simp [out,empty,opsRun,Op.apply,packet,PredictionOutputMachine.packet,hxs,QueryListMachine.inputList,Data.list]

end WithSequence

theorem code_exec (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (F : Finset (Edge G))
    (h : Hidden G) (bits : ℕ → Bool) (cap i asks : ℕ) (_hcap : cap≤caps.eval n)
    (s : Store 75) (_hin : s 74=SampledCoarseMachine.input (edgeList F) cap),
    let v := result F h bits cap i
    Traces (Partial.predictor F Partial.coarseDenominator) h bits cap i (v.map decode) ∧ i≤v.next ∧
      ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 code
        s i asks out v.next (asks+v.queries) c ∧ c≤P.eval n ∧ Returned v out := by
  obtain ⟨P,works⟩ := WithSequence.code_exec three caps
  refine ⟨P,?_⟩
  intro n G F h bits cap i asks hc s hs
  have eq : WithSequence.source three F=Partial.predictor F Partial.coarseDenominator := by
    by_cases hF : F.Nonempty
    · exact (dif_pos hF).trans (program_eq F hF (positive F hF).1 (positive F hF).2).symm
    · simp only [WithSequence.source,Partial.predictor,dif_neg hF]; rfl
  rw [← eq]
  exact works F h bits cap i asks hc s hs

def inputStore (F : Finset (Edge G)) (cap : ℕ) : Store 75 := fun j =>
  if j=74 then SampledCoarseMachine.input (edgeList F) cap else .nil

def inputHeap (F : Finset (Edge G)) (cap : ℕ) : HeapState 75 :=
  let d := GeneralizedSorting.Machine.pack [] (SampledCoarseMachine.input (edgeList F) cap)
  ⟨d.1,fun j => if j=74 then d.2 else 0⟩

theorem word_refinement (caps : Polynomial ℕ) : ∃ fuel time : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (F : Finset (Edge G))
    (h : Hidden G) (bits : ℕ → Bool) (cap i asks : ℕ) (_hc : cap≤caps.eval n),
    let heap := inputHeap F cap
    let v := result F h bits cap i
    let r := code.wordResult (Repair.graph G) 0 1 13 heap (fuel.eval n) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) i asks
    Traces (Partial.predictor F Partial.coarseDenominator) h bits cap i (v.map decode) ∧
      r.value.pc.val=code.codeSize ∧ r.nextBit=v.next ∧ r.queries=asks+v.queries ∧
      RAM.weightedInstructionBudget (RAM.wordWidth (code.compilationBound heap (fuel.eval n))) (8*fuel.eval n) ≤ time.eval n ∧
      r.value.state.readData v.cap (r.value.state.regs 1)=Data.unary v.cap ∧
      r.value.state.readData 1 (r.value.state.regs 2)=Data.bit v.value.isSome ∧
      ∀ x, v.value=some x → r.value.state.readData (packet x).nodes (r.value.state.regs 0)=packet x := by
  obtain ⟨P,hP⟩ := code_exec caps
  let space : Polynomial ℕ := X+caps+X^2*(2*X+2)+2
  refine ⟨P,8*P*(space+8*P+C (code.codeSize+79)),?_⟩
  intro n G F h bits cap i asks hc
  let heap := inputHeap F cap
  let s := inputStore F cap
  have rep : StoreRep heap s := by
    intro j; by_cases hj : j=74
    · simpa only [heap,inputHeap,s,inputStore,hj,if_pos rfl] using (pack_spec [] (SampledCoarseMachine.input (edgeList F) cap)).2.2
    · simp only [heap,inputHeap,s,inputStore,hj,if_false]; exact Represents.nil
  have bounded : heap.heap.Bounded := pack_bounded [] _ (by intro x hx; simp at hx)
  have hs : heap.heap.length≤space.eval n := by
    have hsize := SampledCoarseMachine.input_size (edgeList F) cap
    rw [edgeList_length] at hsize
    simp only [space,eval_add,eval_X,eval_pow,eval_mul,eval_ofNat]
    exact hsize.trans (by gcongr; exact Partial.edge_count F)
  obtain ⟨law,_,out,c,ho,ht,ret⟩ := hP F h bits cap i asks hc s (by simp [s,inputStore])
  obtain ⟨pc,hi,hq,g,hg,hr⟩ := ho.compile_words (by decide) heap rep bounded _ ht
  have hb (b : Bool) : (Data.bit b).nodes≤1 := by cases b <;> decide
  refine ⟨@law,pc,hi,hq,?_,(representedWord_readData g out _ hg hr 1 _ (by rw [ret.cap,Data.unary_nodes])).trans ret.cap,
    (representedWord_readData g out _ hg hr 2 _ (ret.flag ▸ hb _)).trans ret.flag,?_⟩
  · simp only [eval_mul,eval_add,eval_C,eval_ofNat]
    unfold RAM.weightedInstructionBudget RAM.wordWidth; apply Nat.mul_le_mul_left
    have hl := Nat.log2_le_self (code.compilationBound heap (P.eval n))
    dsimp only [Block.compilationBound,heap] at hl hs ⊢; omega
  · intro x hx; have he := ret.output x hx
    exact (representedWord_readData g out _ hg hr 0 _ (by rw [he])).trans he

end OptimalSorting.OrdinaryPredictorMachine
