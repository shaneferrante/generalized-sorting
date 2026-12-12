import OptimalSorting.PredictionOutputMachine

namespace OptimalSorting.OrdinaryPredictorMachine
open Model Incidences Finset FiniteProgram SampleCount GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open TrainingStagesMachine (low low_inj coarseRegs coarse_inj)
open CallTrace
variable {n : ℕ} {G : Graph n}

abbrev Output (G : Graph n) := Finset (Edge G) × List (Vertex n)
def decode (x : Output G) : Partial.Prediction G := ⟨x.1,orderPredict x.2⟩
def packet (x : Output G) := PredictionOutputMachine.packet x.1 x.2

def finish (F : Finset (Edge G)) (xs : List (Vertex n)) (D : ℕ)
    (v : OrdinarySequenceMachine.Value (predictArray F (orderPredict xs) D)) : Output G :=
  ⟨(Partial.finish (predictArray F (orderPredict xs) D) v).pending,xs⟩

def continuation (F : Finset (Edge G)) (hn : 0<n) (hw : 0<F.card ⌈/⌉ n) (xs : List (Vertex n)) :=
  let a := predictArray F (orderPredict xs) (F.card ⌈/⌉ n)
  (runStages a.allSlots (Partial.ordinaryStages a hw hn) 3).map (finish F xs (F.card ⌈/⌉ n))

def tail (F : Finset (Edge G)) (hn : 0<n) (hw : 0<F.card ⌈/⌉ n) (h : Hidden G) (bits : ℕ → Bool)
    (cap i : ℕ) (xs : List (Vertex n)) :=
  let a := predictArray F (orderPredict xs) (F.card ⌈/⌉ n)
  (OrdinarySequenceMachine.result a hw hn cap i h (SamplerWork.coinTape bits) 3).map (finish F xs (F.card ⌈/⌉ n))

theorem program_eq (F : Finset (Edge G)) (hF : F.Nonempty) (hn : 0<n) (hw : 0<F.card ⌈/⌉ n) :
    Partial.predictor F Partial.coarseDenominator =
      ((Partial.coarseDraw F hF Partial.coarseDenominator).bind (continuation F hn hw)).map decode := by
  simp only [Partial.predictor,dif_pos hF,dif_pos hn,dif_pos hw]
  unfold FiniteProgram.map
  rw [ColumnDraw.bind_assoc]
  congr 1; funext xs
  simp only [continuation,Partial.fromCoarse,FiniteProgram.map]
  rw [ColumnDraw.bind_assoc]
  rfl

def train := TrainingStagesMachine.train
def afterTraining := Block.seq TrainingStagesMachine.stages (.base (.pure PredictionOutputMachine.code))
def active : Block 75 := .seq train (.branch 29 (.base (.pure (opsCode TrainingStagesMachine.fail))) afterTraining)

set_option maxRecDepth 30000 in
theorem train_exec (F : Finset (Edge G)) (h : Hidden G) (tape : ℕ → Fin 2) (cap i asks : ℕ) (s : Store 75)
    (h74 : s 74=SampledCoarseMachine.input (edgeList F) cap) :
    let draws := VectorDraw.choices (edgeList F).length tape (CoarseCountMachine.count n) cap i
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 train s i asks out draws.next
      (asks+(if draws.value.isSome then CoarseCountMachine.count n else 0)) c ∧ c ≤ SampledCoarseMachine.runBudget n F.card cap+2 ∧
      out 28=Data.unary draws.cap ∧ out 29=Data.bit draws.value.isSome ∧ out 74=s 74 ∧
      ∀ w, draws.value=some w →
        let a := SampledCoarseMachine.array F h w
        out 18=SplitMachine.table a false ∧ out 15=SplitMachine.table a true ∧ out 17=SplitMachine.arcs a ∧
        out 11=Data.unary a.width ∧ out 23=Data.list ((SampledCoarseMachine.ordering F h w).map fun v => Data.unary v.val) := by
  let d := (Op.copy (25:Fin 75) 74).apply s
  have hd : Exec (.op (.copy 25 74)) s d 1 := .op _ _
  obtain ⟨u,c,hu,hc,h28,h29,hout⟩ := SampledCoarseMachine.coarse_exec F h tape cap i asks (d ∘ coarseRegs) (by exact h74)
  obtain ⟨out,ho,r⟩ := hu.rename _ coarse_inj d rfl
  have hf : (74:Fin 75) ∉ (SampledCoarseMachine.coarseBlock.rename coarseRegs).writes := by
    rw [Block.rename_writes]; rintro hm; obtain ⟨k,_,hk⟩ := mem_image.mp hm
    have bound : ∀ k : Fin 30, coarseRegs k≠74 := by decide
    exact bound k hk
  refine ⟨out,_,BlockExec.seq (.base (.pure hd i)) ho,by omega,(congrFun r 28).trans h28,(congrFun r 29).trans h29,ho.frame 74 hf,?_⟩
  intro w hw
  obtain ⟨h18,h15,h17,h11,h23⟩ := hout w hw
  exact ⟨(congrFun r 18).trans h18,(congrFun r 15).trans h15,(congrFun r 17).trans h17,(congrFun r 11).trans h11,(congrFun r 23).trans h23⟩

/-- A sequence of ordinary pair stages starts from one split and returns its
actual surviving slot mask. The coarse training and physical output code are
shared by all certified stage schedules. -/
structure Sequence where
  stages : ℕ
  block : Block 73
  source : ∀ {n : ℕ} {G : Graph n} (a : Incidences.Array G), 0<a.width → 0<n →
    FiniteProgram G (OrdinarySequenceMachine.Value a)
  trace : ∀ {n : ℕ} {G : Graph n} (a : Incidences.Array G), 0<a.width → 0<n →
    ℕ → ℕ → Hidden G → (ℕ → Fin 2) → Result (OrdinarySequenceMachine.Value a)
  steps : ∀ caps : Polynomial ℕ, ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (a : Incidences.Array G)
    (hw : 0<a.width) (hn : 0<n) (_hm : a.edges.length≤n^2) (_hd : a.width≤n) (h : Hidden G) (bits : ℕ → Bool)
    (cap i asks : ℕ) (_hc : cap≤caps.eval n) (s : Store 73) (_hs : StageCallMachine.Inputs a a.allSlots 0 0 cap s),
    let tape := SamplerWork.coinTape bits
    let v := trace a hw hn cap i h tape
    Traces (source a hw hn) h bits cap i v ∧ i≤v.next ∧
      v.cap≤cap+stages*((3*n^2+2)*DrawWork.sampleLimit n) ∧
      ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 block s i asks out v.next
        (asks+v.queries) c ∧ c≤P.eval n ∧ OrdinarySequenceMachine.Public a out ∧ OrdinarySequenceMachine.Returned a v out

def three : Sequence where
  stages := 3
  block := OrdinarySequenceMachine.code 3
  source a hw hn := runStages a.allSlots (Partial.ordinaryStages a hw hn) 3
  trace a hw hn cap i h tape := OrdinarySequenceMachine.result a hw hn cap i h tape 3
  steps caps := OrdinarySequenceMachine.steps caps 3

namespace WithSequence
def continuation (seq : Sequence) (F : Finset (Edge G)) (hn : 0<n) (hw : 0<F.card ⌈/⌉ n) (xs : List (Vertex n)) :=
  let a := predictArray F (orderPredict xs) (F.card ⌈/⌉ n)
  (seq.source a hw hn).map (finish F xs (F.card ⌈/⌉ n))

def tail (seq : Sequence) (F : Finset (Edge G)) (hn : 0<n) (hw : 0<F.card ⌈/⌉ n) (h : Hidden G) (bits : ℕ → Bool)
    (cap i : ℕ) (xs : List (Vertex n)) :=
  let a := predictArray F (orderPredict xs) (F.card ⌈/⌉ n)
  (seq.trace a hw hn cap i h (SamplerWork.coinTape bits)).map (finish F xs (F.card ⌈/⌉ n))

def stages (seq : Sequence) : Block 75 :=
  .seq (.base (.pure TrainingStagesMachine.prepare)) (seq.block.rename (low (by decide)))
def afterTraining (seq : Sequence) := Block.seq (stages seq) (.base (.pure PredictionOutputMachine.code))
def active (seq : Sequence) : Block 75 := .seq train (.branch 29 (.base (.pure (opsCode TrainingStagesMachine.fail))) (afterTraining seq))

set_option maxRecDepth 30000 in
theorem after_exec (seq : Sequence) (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (F : Finset (Edge G))
    (hn : 0<n) (hw : 0<F.card ⌈/⌉ n) (h : Hidden G) (bits : ℕ → Bool) {k : ℕ} (w : Tape k (Fin (edgeList F).length))
    (start cap i asks : ℕ) (_hcap : cap≤caps.eval n) (s : Store 75) (_input : s 74=SampledCoarseMachine.input (edgeList F) start),
    let xs := SampledCoarseMachine.ordering F h w
    let a := SampledCoarseMachine.array F h w
    s 11=Data.unary a.width → s 15=SplitMachine.table a true → s 18=SplitMachine.table a false → s 17=SplitMachine.arcs a →
    s 28=Data.unary cap → s 23=Data.list (xs.map fun v => Data.unary v.val) →
    let z := tail seq F hn hw h bits cap i xs
    Traces (continuation seq F hn hw xs) h bits cap i z ∧ i≤z.next ∧
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 (afterTraining seq)
      s i asks out z.next (asks+z.queries) c ∧ c≤P.eval n ∧ out 1=Data.unary z.cap ∧ out 2=Data.bit z.value.isSome ∧
      ∀ x, z.value=some x → out 0=packet x := by
  open Polynomial in
    obtain ⟨Q,hQ⟩ := seq.steps caps
    refine ⟨Q+27*X^2+85,?_⟩
    intro n G F hn hw h bits k w start cap i asks hcap s hinput xs a h11 h15 h18 h17 h28 h23
    let tape := SamplerWork.coinTape bits
    let v := seq.trace a hw hn cap i h tape
    obtain ⟨d,c,hd,hc,args,d73⟩ := TrainingStagesMachine.prepare_exec F h w cap start s hinput h11 h15 h18 h17 h28 h23
    have hm : a.edges.length≤n^2 := by simpa only [a,SampledCoarseMachine.array,predictArray,edgeList_length] using Partial.edge_count F
    obtain ⟨law,hi,_,u,b,hu,hb,_,returned⟩ := hQ a hw hn hm (Partial.density_bounds F hn).2.1 h bits cap i asks hcap _ args
    obtain ⟨g,hg,r⟩ := hu.rename _ (low_inj _) d rfl
    have run : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 (stages seq)
        s i asks g v.next (asks+v.queries) _ := BlockExec.seq (.base (.pure hd i)) hg
    have frame (k : Fin 75) (hk : 73≤k.val) : g k=d k := by
      apply hg.frame; rw [Block.rename_writes]; rintro hm; obtain ⟨j,_,rfl⟩ := mem_image.mp hm
      exact (Nat.not_le_of_gt j.isLt) hk
    have d74 : d 74=s 74 := hd.frame 74 (by decide)
    have g1 : g 1=Data.unary v.cap := (congrFun r 1).trans returned.cap
    have g2 : g 2=Data.bit v.value.isSome := (congrFun r 2).trans returned.flag
    have hsize := Partial.edge_count F
    have price (z : ℕ) (hz : z≤19*F.card+38) : 1+(1+c+b)+z≤(Q+27*X^2+85).eval n := by
      simp only [Polynomial.eval_add,eval_mul,eval_pow,eval_X,eval_ofNat]
      unfold TrainingStagesMachine.budget at hc
      omega
    refine ⟨@Traces.map _ _ _ _ _ _ _ _ _ _ law (finish F xs (F.card ⌈/⌉ n)),hi,?_⟩
    cases hv : v.value with
    | none =>
      have nil2 : g 2=.nil := by simpa [hv,Data.bit] using g2
      have last := PredictionOutputMachine.failed g nil2
      refine ⟨g,_,BlockExec.seq run (.base (.pure last _)),price 2 (by omega),g1,?_,?_⟩
      · simpa only [tail,Result.map,Option.isSome_map] using g2
      · change ∀ x, v.value.map _=some x → _; simp [hv]
    | some x =>
      have hok : g 2=Data.bit true := by simpa [hv] using g2
      obtain ⟨out,k,ho,hk,h0,h1,h2⟩ := PredictionOutputMachine.code_exec F xs (F.card ⌈/⌉ n) v.cap start x g
        ((frame _ (by decide)).trans (d74.trans hinput)) ((frame _ (by decide)).trans d73)
        ((congrFun r 0).trans (returned.output _ hv)) g1 hok
      refine ⟨out,_,BlockExec.seq run (.base (.pure ho _)),price _ hk,h1,?_,?_⟩
      · change out 2=Data.bit (v.value.map _).isSome; simpa [hv] using h2
      · change ∀ y, v.value.map _=some y → _; rw [hv]; rintro _ ⟨⟩; exact h0

end WithSequence

set_option maxRecDepth 30000 in
theorem after_exec (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (F : Finset (Edge G))
    (hn : 0<n) (hw : 0<F.card ⌈/⌉ n) (h : Hidden G) (bits : ℕ → Bool) {k : ℕ} (w : Tape k (Fin (edgeList F).length))
    (start cap i asks : ℕ) (_hcap : cap≤caps.eval n) (s : Store 75) (_input : s 74=SampledCoarseMachine.input (edgeList F) start),
    let xs := SampledCoarseMachine.ordering F h w
    let a := SampledCoarseMachine.array F h w
    s 11=Data.unary a.width → s 15=SplitMachine.table a true → s 18=SplitMachine.table a false → s 17=SplitMachine.arcs a →
    s 28=Data.unary cap → s 23=Data.list (xs.map fun v => Data.unary v.val) →
    let z := tail F hn hw h bits cap i xs
    Traces (continuation F hn hw xs) h bits cap i z ∧ i≤z.next ∧
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 afterTraining
      s i asks out z.next (asks+z.queries) c ∧ c≤P.eval n ∧ out 1=Data.unary z.cap ∧ out 2=Data.bit z.value.isSome ∧
      ∀ x, z.value=some x → out 0=packet x := WithSequence.after_exec three caps

end OptimalSorting.OrdinaryPredictorMachine
