import OptimalSorting.StageParametersMachine
import OptimalSorting.ScreenedPairRAM
import OptimalSorting.PairCallTrace

namespace OptimalSorting.StageCallMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine PairDrawMachine PairSampling SamplerPairMachine SearchProgram.Layout FirstWitnessMachine
open StageParametersMachine
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤73) : Fin r → Fin 73 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤73) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 73 => j.val) e)

structure Inputs (a : Incidences.Array G) (A : Finset ℕ) (q M cap : ℕ) (s : Store 73) : Prop where
  vertices : s 64 = Data.unary n
  width : s 65 = Data.unary a.width
  scale : s 66 = Data.unary q
  root : s 67 = Data.unary M
  cols : s 68 = SplitMachine.table a true
  rows : s 69 = SplitMachine.table a false
  mask : s 70 = liveMask a A
  arcs : s 71 = SplitMachine.arcs a
  capVal : s 72 = Data.unary cap

def load : List (Op 73) := [.copy 30 64,.copy 31 65,.copy 32 66,.copy 33 67,
  .clear 34,.clear 35,.clear 36,.clear 37,.clear 38,.clear 39,.clear 40,.clear 41,.clear 42,.clear 43,.clear 44,.clear 45]
def install : List (Op 73) := [.copy 44 38,.copy 49 39,.copy 50 40,.copy 42 36,.copy 43 37,.copy 46 35,
  .copy 38 68,.copy 39 69,.copy 40 70,.copy 41 65,.copy 45 64,.copy 47 71,.copy 1 72]
def exponent (j : Fin 3) := Partial.rateExponent j.val

/-- Integer programs for the same screened pair may install different witness
counts. The bank specification fixes every other input to the pair. -/
structure Parameters (seed : Bool) where
  instructions : List (ParameterProgram.Instruction 16)
  witnesses : ℕ → ℕ → ℕ
  spec : ∀ n D q M, BankOutputs seed n D q M (witnesses n D)
    (ParameterProgram.run (entry n D q M) instructions)

namespace WithParameters

def prepare (seed : Bool) (rates : Parameters seed) : Code 73 := .seq (opsCode load)
  (.seq ((ParameterProgram.code rates.instructions).rename (low (by decide))) (opsCode install))
def code (seed : Bool) (rates : Parameters seed) : Block 73 := .seq (.base (.pure (prepare seed rates))) ((ScreenedPairMachine.code seed).rename (low (by decide)))

def budget (seed : Bool) (rates : Parameters seed) (n m D q M cap : ℕ) :=
  63+ParameterProgram.cost (entry n D q M) rates.instructions+
    ScreenedPairMachine.budget seed n m D (maskDraws n D (maskThreshold seed D M)) (screenDraws seed n M)
      (rates.witnesses n D) (rowThreshold seed D q) (maskThreshold seed D M) cap

set_option maxRecDepth 10000 in
theorem prepare_exec (seed : Bool) (rates : Parameters seed) (a : Incidences.Array G) (A : Finset ℕ) (q M cap : ℕ)
    (s : Store 73) (hs : Inputs a A q M cap s) :
    let t := rowThreshold seed a.width q
    let th := maskThreshold seed a.width M
    let args := fun d : Store 73 => d ∘ low (r:=49) (by decide)
    ∃ d c, Exec (prepare seed rates) s d c ∧ c≤62+ParameterProgram.cost (entry n a.width q M) rates.instructions ∧
      Args a A (maskDraws n a.width th) (length seed (screenDraws seed n M)) (rates.witnesses n a.width) (args d) ∧
      d 46 = Data.unary th ∧ d 47 = SplitMachine.arcs a ∧ d 49 = Data.unary (2*t) ∧
      d 50 = Data.unary ((2*n) ⌈/⌉ (t+1)) ∧ d 1 = Data.unary cap := by
  let f := opsRun load s
  have hf : Exec (opsCode load) s f 33 := opsCode_exec ..
  have rep : ParameterProgram.Represents (f ∘ low (by decide)) (entry n a.width q M) := by
    intro k; fin_cases k <;> simp [f,load,opsRun,Op.apply,low,Function.comp_apply,ParameterProgram.slot,entry,hs.vertices,hs.width,hs.scale,hs.root,Data.unary]
  obtain ⟨u,c,hu,hc,hout⟩ := ParameterProgram.code_exec rates.instructions _ _ rep
  obtain ⟨g,hg,r⟩ := hu.rename _ (low_inj _) f rfl
  let result := ParameterProgram.run (entry n a.width q M) rates.instructions
  have read (k : Fin 16) : g (low (by decide) (ParameterProgram.slot k)) = Data.unary (result k) := (congrFun r _).trans (hout k)
  have keep (k : Fin 73) (hk : 64≤k.val) : g k = s k := by
    have fr : k∉((ParameterProgram.code rates.instructions).rename (low (by decide))).writes := by
      rw [Code.rename_writes]; rintro hm
      obtain ⟨z,_,rfl⟩ := mem_image.mp hm
      have hlt := z.isLt
      change 64≤z.val at hk
      omega
    have fl : ∀ k : Fin 73, 64≤k.val → k∉(opsCode load).writes := by decide
    exact (hg.frame _ fr).trans (hf.frame _ (fl _ hk))
  have spec := rates.spec n a.width q M
  let d := opsRun install g
  have hd : Exec (opsCode install) g d 27 := opsCode_exec ..
  dsimp only
  refine ⟨d,_,Exec.seq hf (Exec.seq hg hd),by omega,?_,?_,?_,?_,?_,?_⟩
  · constructor
    · exact (keep 68 (by decide)).trans hs.cols
    · exact (keep 69 (by decide)).trans hs.rows
    · exact (keep 70 (by decide)).trans hs.mask
    · exact (keep 65 (by decide)).trans hs.width
    · exact (read 6).trans (congrArg Data.unary spec.masks)
    · exact (read 7).trans (congrArg Data.unary spec.screen)
    · exact (read 8).trans (congrArg Data.unary spec.witnesses)
    · exact (keep 64 (by decide)).trans hs.vertices
  · exact (read 5).trans (congrArg Data.unary spec.threshold)
  · exact (keep 71 (by decide)).trans hs.arcs
  · exact (read 9).trans (congrArg Data.unary spec.quota)
  · exact (read 10).trans (congrArg Data.unary spec.cap)
  · exact (keep 72 (by decide)).trans hs.capVal

def result (seed : Bool) (rates : Parameters seed) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots)
    (hd : 0<a.width) (hp : (padding n a.width).Nonempty) (q M cap i : ℕ) (h : Hidden G) (tape : ℕ → Fin 2) :=
  let t := rowThreshold seed a.width q
  let th := maskThreshold seed a.width M
  ScreenedPairMachine.trace seed a A ha hd hp (maskDraws n a.width th) (screenDraws seed n M)
    (rates.witnesses n a.width) t th ((2*n) ⌈/⌉ (t+1)) cap i h tape

def source (seed : Bool) (rates : Parameters seed) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots)
    (hd : 0<a.width) (hp : (padding n a.width).Nonempty) (q M : ℕ) :=
  let t := rowThreshold seed a.width q
  let th := maskThreshold seed a.width M
  call a A ha hd hp (maskDraws n a.width th) (screenDraws seed n M)
    (rates.witnesses n a.width) t th ((2*n) ⌈/⌉ (t+1)) seed

theorem block_exec (seed : Bool) (rates : Parameters seed) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots)
    (hd : 0<a.width) (hp : (padding n a.width).Nonempty) (q M cap i asks : ℕ) (h : Hidden G) (bits : ℕ → Bool)
    (s : Store 73) (hs : Inputs a A q M cap s) :
    let tape := SamplerWork.coinTape bits
    let v := result seed rates a A ha hd hp q M cap i h tape
    CallTrace.Traces (source seed rates a A ha hd hp q M) h bits cap i v ∧ i≤v.next ∧
      ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 (code seed rates)
        s i asks out v.next (asks+v.queries) c ∧ c≤budget seed rates n a.edges.length a.width q M cap ∧
        out 1=Data.unary v.cap ∧ out 2=Data.bit v.value.isSome ∧
        ∀ x, v.value=some x → out 0=SearchPassMachine.encode a x := by
  let tape := SamplerWork.coinTape bits
  let t := rowThreshold seed a.width q
  let th := maskThreshold seed a.width M
  let k := maskDraws n a.width th
  let l := screenDraws seed n M
  let N := rates.witnesses n a.width
  let K := (2*n) ⌈/⌉ (t+1)
  have heq : seed=false → th=t := by rintro rfl; rfl
  obtain ⟨d,dc,hprep,hc,hin,d46,d47,d49,d50,d1⟩ := prepare_exec seed rates a A q M cap s hs
  let args := d ∘ low (r:=49) (by decide)
  let draws := path a A hd hp k l N seed tape cap i
  have hadv : i≤draws.next := by
    cases seed with
    | false => exact (ordinary_checked a A ha hd hp k l N args hin).advances tape cap i
    | true => exact (SeedDraw.seeded_checked a A ha hd hp k l N args hin).advances tape cap i
  refine ⟨ScreenedPairMachine.call_traces seed a A ha hd hp k l N t th K cap i heq h bits args hin,hadv,?_⟩
  obtain ⟨u,c,hu,hc',u1,u2,u0⟩ := ScreenedPairMachine.block_exec seed a A ha hd hp k l N t th K cap i asks heq h tape
    (d ∘ low (by decide)) args hin (fun _ _ _ => rfl) d1 d46 d47 d49 d50
  obtain ⟨out,ho,r⟩ := hu.rename _ (low_inj _) d rfl
  have hexec := BlockExec.seq (BlockExec.base (RandomRAM.BlockExec.pure hprep i)) ho
  refine ⟨out,_,hexec,by unfold budget; dsimp only [k,t,th,l,N,K] at hc'; omega,(congrFun r 1).trans u1,?_,?_⟩
  · simpa only [result,ScreenedPairMachine.trace,CallTrace.sampled,Option.isSome_map] using (congrFun r 2).trans u2
  · intro x hx
    obtain ⟨w,hw,eq⟩ := Option.map_eq_some_iff.mp hx
    exact eq ▸ (congrFun r 0).trans (u0 w hw)

end WithParameters

def stageParameters (seed : Bool) (j : Fin 3) : Parameters seed :=
  ⟨program seed (exponent j),fun n D => witnessDraws seed n D (exponent j),fun n D q M => outputs seed n D q M (exponent j)⟩

def prepare (seed : Bool) (j : Fin 3) : Code 73 := .seq (opsCode load)
  (.seq ((ParameterProgram.code (program seed (exponent j))).rename (low (by decide))) (opsCode install))
def code (seed : Bool) (j : Fin 3) : Block 73 := .seq (.base (.pure (prepare seed j))) ((ScreenedPairMachine.code seed).rename (low (by decide)))

def budget (seed : Bool) (j : Fin 3) (n m D q M cap : ℕ) :=
  63+ParameterProgram.cost (entry n D q M) (program seed (exponent j))+
    ScreenedPairMachine.budget seed n m D (maskDraws n D (maskThreshold seed D M)) (screenDraws seed n M)
      (witnessDraws seed n D (exponent j)) (rowThreshold seed D q) (maskThreshold seed D M) cap

set_option maxRecDepth 10000 in
theorem prepare_exec (seed : Bool) (j : Fin 3) (a : Incidences.Array G) (A : Finset ℕ) (q M cap : ℕ)
    (s : Store 73) (hs : Inputs a A q M cap s) :
    let t := rowThreshold seed a.width q
    let th := maskThreshold seed a.width M
    let args := fun d : Store 73 => d ∘ low (r:=49) (by decide)
    ∃ d c, Exec (prepare seed j) s d c ∧ c≤62+ParameterProgram.cost (entry n a.width q M) (program seed (exponent j)) ∧
      Args a A (maskDraws n a.width th) (length seed (screenDraws seed n M)) (witnessDraws seed n a.width (exponent j)) (args d) ∧
      d 46 = Data.unary th ∧ d 47 = SplitMachine.arcs a ∧ d 49 = Data.unary (2*t) ∧
      d 50 = Data.unary ((2*n) ⌈/⌉ (t+1)) ∧ d 1 = Data.unary cap :=
  WithParameters.prepare_exec seed (stageParameters seed j) a A q M cap s hs

def result (seed : Bool) (j : Fin 3) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots)
    (hd : 0<a.width) (hp : (padding n a.width).Nonempty) (q M cap i : ℕ) (h : Hidden G) (tape : ℕ → Fin 2) :=
  let t := rowThreshold seed a.width q
  let th := maskThreshold seed a.width M
  ScreenedPairMachine.trace seed a A ha hd hp (maskDraws n a.width th) (screenDraws seed n M)
    (witnessDraws seed n a.width (exponent j)) t th ((2*n) ⌈/⌉ (t+1)) cap i h tape

def source (seed : Bool) (j : Fin 3) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots)
    (hd : 0<a.width) (hp : (padding n a.width).Nonempty) (q M : ℕ) :=
  let t := rowThreshold seed a.width q
  let th := maskThreshold seed a.width M
  call a A ha hd hp (maskDraws n a.width th) (screenDraws seed n M)
    (witnessDraws seed n a.width (exponent j)) t th ((2*n) ⌈/⌉ (t+1)) seed

theorem block_exec (seed : Bool) (j : Fin 3) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots)
    (hd : 0<a.width) (hp : (padding n a.width).Nonempty) (q M cap i asks : ℕ) (h : Hidden G) (bits : ℕ → Bool)
    (s : Store 73) (hs : Inputs a A q M cap s) :
    let tape := SamplerWork.coinTape bits
    let v := result seed j a A ha hd hp q M cap i h tape
    CallTrace.Traces (source seed j a A ha hd hp q M) h bits cap i v ∧ i≤v.next ∧
      ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 (code seed j)
        s i asks out v.next (asks+v.queries) c ∧ c≤budget seed j n a.edges.length a.width q M cap ∧
        out 1=Data.unary v.cap ∧ out 2=Data.bit v.value.isSome ∧
        ∀ x, v.value=some x → out 0=SearchPassMachine.encode a x :=
  WithParameters.block_exec seed (stageParameters seed j) a A ha hd hp q M cap i asks h bits s hs

end OptimalSorting.StageCallMachine
