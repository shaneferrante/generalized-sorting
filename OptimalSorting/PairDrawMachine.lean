import OptimalSorting.SamplerPairMachine

namespace OptimalSorting.PairDrawMachine
open Model Incidences Finset SampleCount GeneralizedSorting GeneralizedSorting.Machine RandomRAM
open PhysicalCellMachine SamplerProduct SamplerPairMachine
variable {n : ℕ} {G : Graph n}

structure Args (a : Incidences.Array G) (R : Finset ℕ) (maskSize screenSize N : ℕ) (args : Store 49) : Prop where
  col : args 38 = SplitMachine.table a true
  row : args 39 = SplitMachine.table a false
  mask : args 40 = liveMask a R
  width : args 41 = Data.unary a.width
  maskSizeReg : args 42 = Data.unary maskSize
  screenSizeReg : args 43 = Data.unary screenSize
  witnessSizeReg : args 44 = Data.unary N
  vertices : args 45 = Data.unary n

def low {r : ℕ} (hr : r ≤ 49) : Fin r → Fin 49 := Fin.castLE hr
theorem low_inj {r : ℕ} (hr : r ≤ 49) : Function.Injective (low hr) :=
  fun _ _ h => Fin.ext (congrArg (fun j : Fin 49 => j.val) h)

def frameAbove (ops : List (Op 49)) := ∀ op∈ops, op.destination.val < 38
theorem ops_frame (ops : List (Op 49)) (h : frameAbove ops) (j : Fin 49) (hj : 38 ≤ j.val) :
    j ∉ (opsCode ops).writes := frame_ops _ _ (fun op hop h' => (Nat.not_le_of_gt (h op hop)) (h' ▸ hj))

def size (screen : Bool) (k l : ℕ) := if screen then l else k
def columnReg (rev : Bool) : Fin 49 := if rev then 39 else 38
def sizeReg (screen : Bool) : Fin 49 := if screen then 43 else 42

def columnInputs (rev screen : Bool) : List (Op 49) := [.copy 30 (columnReg rev),.copy 31 40,
  .copy 32 41,.copy 33 (sizeReg screen),.copy 34 1]
def columnOutputs : List (Op 49) := [.pair 0 35 29,.copy 1 15,.copy 2 18]
def columnBlock (rev screen : Bool) : Block 49 := .seq (.pure (opsCode (columnInputs rev screen)))
  (.seq (SampledColumnsMachine.sample.rename (low (by decide))) (.pure (opsCode columnOutputs)))

def columnPayload (a : Incidences.Array G) (R : Finset ℕ) (rev : Bool) {k : ℕ}
    (w : Tape (a.columns R rev).card (Tape k (Fin a.width))) := Data.pair
  (Data.list (SampledColumnsMachine.labels a R rev)) (SampledColumnsMachine.tapes (a.columns R rev) w)

def columnCost (n m D k cap : ℕ) := SampledColumnsMachine.budget n m D k cap+20

theorem column_impl (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (k l N : ℕ)
    (args : Store 49) (hin : Args a R k l N args) (tape : ℕ → Fin 2) (rev screen : Bool) :
    Implements tape args (columnBlock rev screen) (ColumnDraw.groups a.width (size screen k l) tape (a.columns R rev).card)
      (columnPayload a R rev) (columnCost n a.edges.length a.width (size screen k l)) := by
  intro cap i s hctx hcap
  let ops := columnInputs rev screen
  let b := opsRun ops s
  have hb : Exec (opsCode ops) s b 11 := opsCode_exec ..
  have hlow : frameAbove ops := by
    intro op hop; simp [ops,columnInputs] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl <;> simp only [Op.destination] <;> decide
  have hcol : s (columnReg rev) = SplitMachine.table a (!rev) := by
    cases rev
    · exact (hctx 38 (by decide) (by decide)).trans hin.col
    · exact (hctx 39 (by decide) (by decide)).trans hin.row
  have hk : s (sizeReg screen) = Data.unary (size screen k l) := by
    cases screen
    · exact (hctx 42 (by decide) (by decide)).trans hin.maskSizeReg
    · exact (hctx 43 (by decide) (by decide)).trans hin.screenSizeReg
  have hmask := (hctx 40 (by decide) (by decide)).trans hin.mask
  have hD := (hctx 41 (by decide) (by decide)).trans hin.width
  have hsmall : SampledColumnsMachine.Inputs a R rev (size screen k l) cap (b ∘ low (by decide)) := by
    constructor
    · simpa [b,ops,columnInputs,low,Function.comp_apply,opsRun,Op.apply] using hcol
    · simpa [b,ops,columnInputs,low,Function.comp_apply,opsRun,Op.apply] using hmask
    · simpa [b,ops,columnInputs,low,Function.comp_apply,opsRun,Op.apply] using hD
    · cases screen <;> simpa [b,ops,columnInputs,low,Function.comp_apply,opsRun,Op.apply,sizeReg] using hk
    · simpa [b,ops,columnInputs,low,Function.comp_apply,opsRun,Op.apply] using hcap
  obtain ⟨u,c,hu,hc,h15,h18,h35,h29⟩ := SampledColumnsMachine.sample_exec a R hr rev _ cap i tape _ hsmall
  obtain ⟨g,hg,hrep⟩ := hu.rename _ (low_inj _) b rfl
  let out := opsRun columnOutputs g
  have ho : Exec (opsCode columnOutputs) g out 7 := opsCode_exec ..
  have hsave (j : Fin 49) (hj : 38 ≤ j.val) : out j = s j := by
    have h1 : frameAbove columnOutputs := by
      intro op hop; simp [columnOutputs] at hop; rcases hop with rfl | rfl | rfl <;> decide
    exact (ho.frame j (ops_frame _ h1 j hj)).trans
      ((hg.frame j (RandomRAM.castLE_not_mem_writes _ _ j (by omega))).trans (hb.frame j (ops_frame _ hlow j hj)))
  refine ⟨out,_,BlockExec.seq (.pure hb i) (BlockExec.seq hg (.pure ho _)),by unfold columnCost; omega,
    fun j h h' => (hsave j h).trans (hctx j h h'),hsave 48 (by decide),?_,?_,?_⟩
  · simpa [out,columnOutputs,opsRun,Op.apply] using (congrFun hrep 15).trans h15
  · simpa [out,columnOutputs,opsRun,Op.apply] using (congrFun hrep 18).trans h18
  · intro w hw
    have hlabels : g 35 = _ := (congrFun hrep 35).trans h35
    have htapes : g 29 = _ := (congrFun hrep 29).trans (h29 w hw)
    simp [out,columnOutputs,opsRun,Op.apply,columnPayload,hlabels,htapes]

def witnessInputs : List (Op 49) := [.copy 22 45,.copy 25 41,.copy 16 44,.copy 15 1]
def witnessOutputs : List (Op 49) := [.copy 0 21,.copy 1 15,.copy 2 18]
def witnessBlock : Block 49 := .seq (.pure (opsCode witnessInputs))
  (.seq (WitnessMachine.block.rename (low (by decide))) (.pure (opsCode witnessOutputs)))
def witnessCost (n D N cap : ℕ) := WitnessMachine.budget n D N cap+18

theorem witness_impl (a : Incidences.Array G) (R : Finset ℕ) (k l N : ℕ) (args : Store 49) (hin : Args a R k l N args)
    (tape : ℕ → Fin 2) : Implements tape args witnessBlock
      (VectorDraw.choices (WitnessMachine.domain n a.width) tape N) WitnessMachine.indices (witnessCost n a.width N) := by
  intro cap i s hctx hcap
  let b := opsRun witnessInputs s
  have hb : Exec (opsCode witnessInputs) s b 9 := opsCode_exec ..
  have hn := (hctx 45 (by decide) (by decide)).trans hin.vertices
  have hD := (hctx 41 (by decide) (by decide)).trans hin.width
  have hN := (hctx 44 (by decide) (by decide)).trans hin.witnessSizeReg
  obtain ⟨u,c,hu,hc,h15,h18,h21⟩ := WitnessMachine.block_exec n a.width N cap i tape (b ∘ low (by decide))
    (by simpa [b,witnessInputs,opsRun,Op.apply,low,Function.comp_apply] using hn)
    (by simpa [b,witnessInputs,opsRun,Op.apply,low,Function.comp_apply] using hD)
    (by simpa [b,witnessInputs,opsRun,Op.apply,low,Function.comp_apply] using hN)
    (by simpa [b,witnessInputs,opsRun,Op.apply,low,Function.comp_apply] using hcap)
  obtain ⟨g,hg,hrep⟩ := hu.rename _ (low_inj _) b rfl
  let out := opsRun witnessOutputs g
  have ho : Exec (opsCode witnessOutputs) g out 7 := opsCode_exec ..
  have hsave (j : Fin 49) (hj : 38≤j.val) : out j = s j := by
    have h1 : frameAbove witnessOutputs := by
      intro op hop; simp [witnessOutputs] at hop; rcases hop with rfl | rfl | rfl <;> decide
    have h2 : frameAbove witnessInputs := by
      intro op hop; simp [witnessInputs] at hop; rcases hop with rfl | rfl | rfl | rfl <;> decide
    exact (ho.frame j (ops_frame _ h1 j hj)).trans
      ((hg.frame j (RandomRAM.castLE_not_mem_writes _ _ j (by omega))).trans (hb.frame j (ops_frame _ h2 j hj)))
  refine ⟨out,_,BlockExec.seq (.pure hb i) (BlockExec.seq hg (.pure ho _)),by unfold witnessCost; omega,
    fun j h h' => (hsave j h).trans (hctx j h h'),hsave 48 (by decide),?_,?_,?_⟩
  · simpa [out,witnessOutputs,opsRun,Op.apply] using (congrFun hrep 15).trans h15
  · simpa [out,witnessOutputs,opsRun,Op.apply] using (congrFun hrep 18).trans h18
  · intro w hw; simpa [out,witnessOutputs,opsRun,Op.apply] using (congrFun hrep 21).trans (h21 w hw)

end OptimalSorting.PairDrawMachine
