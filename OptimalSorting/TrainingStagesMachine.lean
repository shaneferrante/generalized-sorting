import OptimalSorting.OrdinarySequenceRAM
import OptimalSorting.CoarseCallTrace

namespace OptimalSorting.TrainingStagesMachine
open Model Incidences Finset SampleCount FiniteProgram GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤75) : Fin r → Fin 75 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤75) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 75 => j.val) e)

/-- Both parts use one oracle device at registers 0, 1, 13. -/
def coarseRegs (v : Fin 30) : Fin 75 :=
  low (by decide) ((Equiv.swap 0 20) ((Equiv.swap 1 21) ((Equiv.swap 13 22) v)))
theorem coarse_inj : Function.Injective coarseRegs := by decide

def train : Block 75 := .seq (.base (.pure (.op (.copy 25 74)))) (SampledCoarseMachine.coarseBlock.rename coarseRegs)
def save : List (Op 75) := [.left 64 74,.copy 65 11,.clear 66,.clear 67,.copy 68 15,.copy 69 18,.copy 71 17,
  .copy 72 28,.copy 73 23,.copy 0 17]
def prepare : Code 75 := .seq (opsCode save) (.seq (lengthCode.rename (low (by decide))) (.seq (.op (.copy 22 1))
  (.seq (fullMaskCode.rename (low (by decide))) (.op (.copy 70 12)))))
def budget (m : ℕ) := 8*m+41

theorem full_mask (a : Incidences.Array G) : liveMask a a.allSlots = Data.list (List.replicate a.edges.length (Data.bit true)) := by
  unfold liveMask CellScanMachine.listData
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map,List.getElem_range,List.getElem_replicate]
    have hj : j<a.edges.length := by simpa using h1
    simp [Array.allSlots,hj]

theorem prepare_exec (F : Finset (Edge G)) (h : Hidden G) {k : ℕ} (w : Tape k (Fin (edgeList F).length)) (cap start : ℕ)
    (s : Store 75) (h74 : s 74 = SampledCoarseMachine.input (edgeList F) start)
    (h11 : s 11 = Data.unary (SampledCoarseMachine.array F h w).width) (h15 : s 15 = SplitMachine.table (SampledCoarseMachine.array F h w) true)
    (h18 : s 18 = SplitMachine.table (SampledCoarseMachine.array F h w) false) (h17 : s 17 = SplitMachine.arcs (SampledCoarseMachine.array F h w))
    (h28 : s 28 = Data.unary cap) (h23 : s 23 = Data.list ((SampledCoarseMachine.ordering F h w).map fun v => Data.unary v.val)) :
    let a := SampledCoarseMachine.array F h w
    ∃ out c, Exec prepare s out c ∧ c≤budget F.card ∧ StageCallMachine.Inputs a a.allSlots 0 0 cap (out ∘ low (by decide)) ∧
      out 73 = Data.list ((SampledCoarseMachine.ordering F h w).map fun v => Data.unary v.val) := by
  let a := SampledCoarseMachine.array F h w
  let arcs := (a.edges.map a.arc).map SplitMachine.arcData
  have hlen : arcs.length=F.card := by simp [arcs,a,SampledCoarseMachine.array,predictArray,edgeList_length]
  let d := opsRun save s
  have hd : Exec (opsCode save) s d 21 := opsCode_exec ..
  obtain ⟨u,hu,u1,_⟩ := lengthCode_exec arcs (d ∘ low (by decide)) (by exact h17)
  obtain ⟨g,hg,r⟩ := hu.rename _ (low_inj _) d rfl
  let b := (Op.copy (22:Fin 75) 1).apply g
  have hb : Exec (.op (.copy 22 1)) g b 1 := .op _ _
  obtain ⟨u,hu,u12⟩ := fullMaskCode_exec arcs.length (b ∘ low (by decide)) (by exact (congrFun r 1).trans u1)
  obtain ⟨v,hv,r'⟩ := hu.rename _ (low_inj _) b rfl
  let out := (Op.copy (70:Fin 75) 12).apply v
  have ho : Exec (.op (.copy 70 12)) v out 1 := .op _ _
  have tail := Exec.seq hg (Exec.seq hb (Exec.seq hv ho))
  have writes : ∀ k : Fin 75,64≤k.val → k≠70 → k∉(Code.seq (lengthCode.rename (low (by decide))) (.seq (.op (.copy 22 1))
      (.seq (fullMaskCode.rename (low (by decide))) (.op (.copy 70 12))))).writes := by decide
  have keep (k : Fin 75) (hk : 64≤k.val) (hne : k≠70) := tail.frame k (writes k hk hne)
  refine ⟨out,_,Exec.seq hd tail,by unfold budget; omega,?_,(keep 73 (by decide) (by decide)).trans h23⟩
  constructor
  · exact (keep 64 (by decide) (by decide)).trans (by change (s 74).left=_; rw [h74]; rfl)
  · exact (keep 65 (by decide) (by decide)).trans h11
  · exact (keep 66 (by decide) (by decide)).trans rfl
  · exact (keep 67 (by decide) (by decide)).trans rfl
  · exact (keep 68 (by decide) (by decide)).trans h15
  · exact (keep 69 (by decide) (by decide)).trans h18
  · rw [full_mask]
    exact (congrFun r' 12).trans (by simpa [arcs] using u12)
  · exact (keep 71 (by decide) (by decide)).trans h17
  · exact (keep 72 (by decide) (by decide)).trans h28

def stages : Block 75 := .seq (.base (.pure prepare)) ((OrdinarySequenceMachine.code 3).rename (low (by decide)))
def fail : List (Op 75) := [.copy 1 28,.clear 2]
def code : Block 75 := .seq train (.branch 29 (.base (.pure (opsCode fail))) stages)

end OptimalSorting.TrainingStagesMachine
