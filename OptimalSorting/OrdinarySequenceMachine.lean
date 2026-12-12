import OptimalSorting.StageCallState
import OptimalSorting.CallTraceComposition

namespace OptimalSorting.OrdinarySequenceMachine
open Model Incidences Finset FiniteProgram PairParameters SampleCount GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine CallTrace
variable {n : ℕ} {G : Graph n}

def index (k : ℕ) : Fin 3 := ⟨min k 2,by omega⟩

theorem rate_index (k : ℕ) : StageCallMachine.exponent (index k) = Partial.rateExponent k := by
  cases k with
  | zero => rfl
  | succ k => cases k with
    | zero => rfl
    | succ k => simp [StageCallMachine.exponent,index,Partial.rateExponent]

def pad (a : Incidences.Array G) (hw : 0<a.width) (hn : 0<n) : (padding n a.width).Nonempty :=
  ⟨0,mem_range.mpr (by positivity)⟩

abbrev Value (a : Incidences.Array G) := Option (Restricted a.allSlots)

def encode (a : Incidences.Array G) (u : Value a) := SearchPassMachine.encode a (u.map Subtype.val)

def next (j : ℕ) (a : Incidences.Array G) (hw : 0<a.width) (hn : 0<n) (cap i : ℕ)
    (h : Hidden G) (tape : ℕ → Fin 2) : Value a → Result (Value a)
  | none => CallTrace.pure none cap i
  | some U => (StageCallMachine.result false (index j) a U.val U.property hw (pad a hw hn) 0 0 cap i h tape).map (restrictOutput U)

def result (a : Incidences.Array G) (hw : 0<a.width) (hn : 0<n) (cap i : ℕ) (h : Hidden G) (tape : ℕ → Fin 2) :
    ℕ → Result (Value a)
  | 0 => CallTrace.pure (some ⟨a.allSlots,Subset.refl _⟩) cap i
  | j+1 =>
    let v := result a hw hn cap i h tape j
    v.bind (next j a hw hn v.cap v.next h tape)

def init : List (Op 73) := [.copy 1 72,.clear 2,.pair 0 70 2,.pair 2 2 2]
def install : List (Op 73) := [.left 70 0,.copy 72 1]
def advance (j : ℕ) : Block 73 := .branch 2 (.base (.pure .skip)) (.branch 0 (.base (.pure .skip))
  (.seq (.base (.pure (opsCode install))) (StageCallMachine.code false (index j))))
def code : ℕ → Block 73
  | 0 => .base (.pure (opsCode init))
  | j+1 => .seq (code j) (advance j)

structure Public (a : Incidences.Array G) (s : Store 73) : Prop where
  vertices : s 64=Data.unary n
  width : s 65=Data.unary a.width
  scale : s 66=Data.unary 0
  root : s 67=Data.unary 0
  cols : s 68=SplitMachine.table a true
  rows : s 69=SplitMachine.table a false
  arcs : s 71=SplitMachine.arcs a

structure Returned (a : Incidences.Array G) (z : Result (Value a)) (s : Store 73) : Prop where
  cap : s 1=Data.unary z.cap
  flag : s 2=Data.bit z.value.isSome
  output : ∀ x, z.value=some x → s 0=encode a x

private theorem agree (j : ℕ) (a : Incidences.Array G) (hw : 0<a.width) (hn : 0<n) (U : Restricted a.allSlots) :
    StageCallMachine.source false (index j) a U.val U.property hw (pad a hw hn) 0 0 = Partial.ordinaryStages a hw hn j U := by
  simp only [StageCallMachine.source,FirstWitnessMachine.call,StageParametersMachine.witnessDraws,rate_index,
    StageParametersMachine.rowThreshold,StageParametersMachine.maskThreshold,StageParametersMachine.screenDraws,
    Bool.false_eq_true,if_false,Partial.ordinaryStages]

private theorem encode_restrict (a : Incidences.Array G) (U : Restricted a.allSlots) (x : Option (Finset ℕ))
    (hx : ∀ V, x=some V → V⊆U.val) : encode a (restrictOutput U x) = SearchPassMachine.encode a x := by
  cases x with
  | none => rfl
  | some V => simp [encode,restrictOutput,inter_eq_left.mpr (hx V rfl)]

theorem initial (a : Incidences.Array G) (cap : ℕ) (s : Store 73) (hs : StageCallMachine.Inputs a a.allSlots 0 0 cap s) (i : ℕ) :
    let d := opsRun init s
    Public a d ∧ Returned a (CallTrace.pure (some ⟨a.allSlots,Subset.refl _⟩) cap i) d := by
  exact ⟨⟨hs.vertices,hs.width,hs.scale,hs.root,hs.cols,hs.rows,hs.arcs⟩,
    hs.capVal,rfl,by rintro _ ⟨⟩; exact congrArg (fun z => Data.pair z .nil) hs.mask⟩

def nextWith (params : StageCallMachine.Parameters false) (a : Incidences.Array G) (hw : 0<a.width)
    (hn : 0<n) (cap i : ℕ) (h : Hidden G) (tape : ℕ → Fin 2) : Value a → Result (Value a)
  | none => CallTrace.pure none cap i
  | some U => (StageCallMachine.WithParameters.result false params a U.val U.property hw (pad a hw hn) 0 0 cap i h tape).map (restrictOutput U)

def advanceWith (params : StageCallMachine.Parameters false) : Block 73 := .branch 2 (.base (.pure .skip))
  (.branch 0 (.base (.pure .skip)) (.seq (.base (.pure (opsCode install))) (StageCallMachine.WithParameters.code false params)))

theorem advance_with_exec (params : StageCallMachine.Parameters false) (j : ℕ) (a : Incidences.Array G) (hw : 0<a.width) (hn : 0<n) 
    (h : Hidden G) (bits : ℕ → Bool) (p : FiniteProgram G (Value a)) (cap i asks : ℕ) (v : Result (Value a))
    (hp : Traces p h bits cap i v) (hi : i≤v.next) (s : Store 73) (pub : Public a s) (hs : Returned a v s) 
    (spec : Stage G a.allSlots)
    (agree : ∀ U : Restricted a.allSlots, StageCallMachine.WithParameters.source false params a U.val U.property hw (pad a hw hn) 0 0=spec j U)
    (capBound : ∀ (U : Restricted a.allSlots) (cap i : ℕ),
      (StageCallMachine.WithParameters.result false params a U.val U.property hw (pad a hw hn) 0 0 cap i h
        (SamplerWork.coinTape bits)).cap≤cap+(3*n^2+2)*DrawWork.sampleLimit n) :
    let tape := SamplerWork.coinTape bits
    let f := nextWith params a hw hn v.cap v.next h tape
    let z := v.bind f
    Traces (p.bind (FiniteProgram.advance spec j)) h bits cap i z ∧ v.next≤z.next ∧
      z.cap≤v.cap+(3*n^2+2)*DrawWork.sampleLimit n ∧
      ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 (advanceWith params) s v.next
        (asks+v.queries) out z.next (asks+z.queries) c ∧ c≤9+StageCallMachine.WithParameters.budget false params n a.edges.length a.width 0 0 v.cap ∧
        Public a out ∧ Returned a z out := by
  let tape := SamplerWork.coinTape bits
  let f := nextWith params a hw hn v.cap v.next h tape
  cases hv : v.value with
  | none =>
    have law := @Traces.bind _ _ _ _ _ _ _ _ _ _ hp hi (FiniteProgram.advance spec j) f
      (fun x hx => by simp [hv] at hx)
    have nil2 : s 2=.nil := by simpa [hv,Data.bit] using hs.flag
    refine ⟨@law,?_,?_,s,2,?_,by omega,pub,?_⟩
    · simp [Result.bind,hv]
    · simp [Result.bind,hv]
    · simpa only [Result.bind,hv] using BlockExec.branch_nil (b := .branch 0 (.base (.pure .skip)) _) nil2 (BlockExec.base (RandomRAM.BlockExec.pure (Exec.skip s) v.next))
    · exact ⟨by simpa [Result.bind,hv] using hs.cap,by simpa [Result.bind,hv] using nil2,by simp [Result.bind,hv]⟩
  | some x =>
    have pair2 : s 2=Data.bit true := by simpa [hv] using hs.flag
    cases x with
    | none =>
      have law := @Traces.bind _ _ _ _ _ _ _ _ _ _ hp hi (FiniteProgram.advance spec j) f
        (fun y hy => by obtain rfl := Option.some.inj (hv.symm.trans hy); exact ⟨@traces_pure _ _ _ _ _ _ _ _,le_rfl⟩)
      have nil0 : s 0=.nil := hs.output _ hv
      refine ⟨@law,?_,?_,s,3,?_,by omega,pub,?_⟩
      · simp [Result.bind,hv,nextWith,CallTrace.pure]
      · simp [Result.bind,hv,nextWith,CallTrace.pure]
      · simpa only [Result.bind,hv,nextWith,CallTrace.pure,Nat.add_zero] using
          BlockExec.branch_pair (a := .base (.pure .skip)) pair2 (BlockExec.branch_nil nil0 (.base (.pure (Exec.skip s) _)))
      · exact ⟨by simpa [Result.bind,hv,nextWith,CallTrace.pure] using hs.cap,by simpa [Result.bind,hv,nextWith,CallTrace.pure] using pair2,
          by rintro _ hx; simp only [Result.bind,hv,nextWith,CallTrace.pure,Option.some.injEq] at hx; subst_vars; exact nil0⟩
    | some U =>
      let b := opsRun install s
      have hb : Exec (opsCode install) s b 5 := opsCode_exec ..
      have mask : s 0 = .pair (liveMask a U.val) .nil := hs.output _ hv
      have args : StageCallMachine.Inputs a U.val 0 0 v.cap b :=
        ⟨pub.vertices,pub.width,pub.scale,pub.root,pub.cols,pub.rows,
          by change (s 0).left=_; rw [mask]; rfl,pub.arcs,hs.cap⟩
      let z := StageCallMachine.WithParameters.result false params a U.val U.property hw (pad a hw hn) 0 0 v.cap v.next h tape
      obtain ⟨localLaw,hnext,out,c,ho,hc,h1,h2,h0⟩ := StageCallMachine.WithParameters.block_exec false params a U.val U.property hw (pad a hw hn)
        0 0 v.cap v.next (asks+v.queries) h bits b args
      rw [agree U] at localLaw
      have law := @Traces.bind _ _ _ _ _ _ _ _ _ _ hp hi (FiniteProgram.advance spec j) f
        (fun y hy => by obtain rfl := Option.some.inj (hv.symm.trans hy); exact ⟨@Traces.map _ _ _ _ _ _ _ _ _ _ localLaw (restrictOutput U),hnext⟩)
      have capBound := capBound U v.cap v.next
      have keep (k : Fin 73) (hk : 64≤k.val) : out k=b k := ho.frame k (StageCallMachine.WithParameters.preserves_public _ _ k hk)
      have keepPub : Public a out := ⟨(keep 64 (by decide)).trans pub.vertices,(keep 65 (by decide)).trans pub.width,
        (keep 66 (by decide)).trans pub.scale,(keep 67 (by decide)).trans pub.root,(keep 68 (by decide)).trans pub.cols,
        (keep 69 (by decide)).trans pub.rows,(keep 71 (by decide)).trans pub.arcs⟩
      refine ⟨@law,?_,?_,out,1+(1+(1+5+c)),?_,by omega,keepPub,?_⟩
      · simpa only [Result.bind,hv,nextWith,Result.map] using hnext
      · simpa only [Result.bind,hv,nextWith,Result.map] using capBound
      · simpa only [Result.bind,hv,nextWith,Result.map,Nat.add_assoc] using BlockExec.branch_pair (a := .base (.pure .skip)) pair2
          (BlockExec.branch_pair (a := .base (.pure .skip)) mask (BlockExec.seq (.base (.pure hb _)) ho))
      · refine ⟨by simpa only [Result.bind,hv,nextWith,Result.map] using h1,by simpa only [Result.bind,hv,nextWith,Result.map,Option.isSome_map] using h2,?_⟩
        intro y hy
        change (v.bind f).value=some y at hy
        have hv' : (z.value.map (restrictOutput U))=some y := by simpa only [Result.bind,hv,f,nextWith,Result.map,z] using hy
        obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hv'
        rw [encode_restrict a U x (fun V hV => StageCallMachine.WithParameters.result_subset _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hV ▸ hx))]
        exact h0 x hx

theorem advance_exec (j : ℕ) (a : Incidences.Array G) (hw : 0<a.width) (hn : 0<n) (hm : a.edges.length≤n^2) (hD : a.width≤n)
    (h : Hidden G) (bits : ℕ → Bool) (p : FiniteProgram G (Value a)) (cap i asks : ℕ) (v : Result (Value a))
    (hp : Traces p h bits cap i v) (hi : i≤v.next) (s : Store 73) (pub : Public a s) (hs : Returned a v s) :
    let tape := SamplerWork.coinTape bits
    let f := next j a hw hn v.cap v.next h tape
    let z := v.bind f
    Traces (p.bind (FiniteProgram.advance (Partial.ordinaryStages a hw hn) j)) h bits cap i z ∧ v.next≤z.next ∧
      z.cap≤v.cap+(3*n^2+2)*DrawWork.sampleLimit n ∧
      ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 (advance j) s v.next
        (asks+v.queries) out z.next (asks+z.queries) c ∧ c≤9+StageCallMachine.budget false (index j) n a.edges.length a.width 0 0 v.cap ∧
        Public a out ∧ Returned a z out :=
  advance_with_exec (StageCallMachine.stageParameters false (index j)) j a hw hn h bits p cap i asks v hp hi s pub hs
    (Partial.ordinaryStages a hw hn) (agree j a hw hn) (fun U c k =>
      StageCallMachine.ordinary_cap (index j) a U.val U.property hw (pad a hw hn) c k h (SamplerWork.coinTape bits) hm hD)

end OptimalSorting.OrdinarySequenceMachine
