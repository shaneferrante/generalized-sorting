import OptimalSorting.OrdinaryPrefixMachine
import OptimalSorting.SeedScreenMachine

namespace OptimalSorting.SeedPrefixMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine PairDrawMachine PairSampling SamplerPairMachine SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

def setup : List (Op 49) := [.copy 37 1,.right 36 0,.left 3 0,.left 31 3,.right 32 3,
  .copy 26 38,.copy 27 40,.copy 28 47,.copy 29 39]
def screened : Block 49 := .seq (.base (.pure (opsCode setup))) (.seq
  (SeedScreenMachine.code.rename (PairDrawMachine.low (by decide))) (.base (.pure (opsCode OrdinaryPrefixMachine.finish))))
def block : Block 49 := .seq (.base sampler) (.branch 2 (.base (.pure .skip)) screened)

def budget (n m D k l N cap : ℕ) := costBound n m D k (l+1) N cap + SeedScreenMachine.budget n m D l m + 32

def family {D l : ℕ} (C : Finset ℕ) (hd : 0<D) (w : Tape C.card (Tape (l+1) (Fin D))) :=
  Independent.extend C (SeedDraw.splitFamily _ (ColumnDraw.asFamily _ w)) (⟨0,hd⟩,Array.blankTape _ l hd)

theorem tapes_eq {D l : ℕ} (C : Finset ℕ) (hd : 0<D) (w : Tape C.card (Tape (l+1) (Fin D))) :
    SampledColumnsMachine.tapes C w = Data.list ((sortRows C).map fun y => SeedScreenMachine.tapeData (family C hd w y)) := by
  rw [SampledColumnsMachine.tapes_eq C w (Array.blankTape _ (l+1) hd)]
  congr 1; apply List.map_congr_left
  intro y hy
  have hyC : y ∈ C := by simpa [sortRows] using hy
  simp only [family,Independent.extend,dif_pos hyC,SeedDraw.splitFamily,SeedDraw.split,OrdinaryMachine.tapeData,
    SeedScreenMachine.tapeData,List.ofFn_succ]
  rfl

def screen (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (hd : 0 < a.width)
    (t l : ℕ) (w : Tape (a.columns R false).card (Tape (l+1) (Fin a.width))) :=
  a.seedScreen R hr (2*t) (family _ hd w)

theorem screened_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (hd : 0 < a.width)
    (k l N t cap i q : ℕ) (h : Hidden G) (tape : ℕ → Fin 2) (w : Tape (a.columns R false).card (Tape (l+1) (Fin a.width)))
    (saved : Data) (s args : Store 49) (hin : Args a R k (l+1) N args) (hctx : Context args s)
    (harcs : args 47 = SplitMachine.arcs a)
    (h0 : s 0 = .pair (columnPayload a R false w) saved) (h1 : s 1 = Data.unary cap) :
    let z := Model.run h (fun _ => false) (screen a R hr hd t l w) 0
    ∃ out c, BlockExec (Repair.graph G) (fun b => b.answer (Repair.hidden h)) tape 0 1 13 screened s i q
      out i (q+z.queries) c ∧ c ≤ SeedScreenMachine.budget n a.edges.length a.width l a.edges.length +30 ∧
      out 0 = .pair (liveMask a z.value) saved ∧ out 1 = Data.unary cap ∧ out 2 = Data.bit true := by
  let f := opsRun setup s
  have hf : Exec (opsCode setup) s f 19 := opsCode_exec ..
  let C := a.columns R false
  let W := family C hd w
  have hh : SeedScreenMachine.Inputs a R (f ∘ PairDrawMachine.low (by decide)) := by
    constructor
    · simpa [f,setup,opsRun,Op.apply,PairDrawMachine.low,Function.comp_apply] using (hctx 38 (by decide) (by decide)).trans hin.col
    · simpa [f,setup,opsRun,Op.apply,PairDrawMachine.low,Function.comp_apply] using (hctx 40 (by decide) (by decide)).trans hin.mask
    · simpa [f,setup,opsRun,Op.apply,PairDrawMachine.low,Function.comp_apply] using (hctx 47 (by decide) (by decide)).trans harcs
    · simpa [f,setup,opsRun,Op.apply,PairDrawMachine.low,Function.comp_apply] using (hctx 39 (by decide) (by decide)).trans hin.row
  have h31 : f 31 = Data.list (SampledColumnsMachine.labels a R false) := by simp [f,setup,opsRun,Op.apply,h0,columnPayload,Data.left]
  have h32 : f 32 = Data.list ((sortRows C).map fun y => SeedScreenMachine.tapeData (W y)) := by
    simpa [f,setup,opsRun,Op.apply,h0,columnPayload,Data.left,Data.right,C,W] using
      tapes_eq C hd w
  obtain ⟨u,c,hu,hc,hu33⟩ := SeedScreenMachine.code_exec a R hr (2*t) W h _ hh h31 h32 (fun _ => false) tape i q
  have he := OrdinaryPrefixMachine.fixed_cursor h (screen a R hr hd t l w) i 0
  have hbits := (a.seedScreen_run h (fun _ => false) 0 R hr (2*t) W).2.2
  have hcursor : i+(Model.run h (fun _ => false) (a.seedScreen R hr (2*t) W) i).bits = i := by
    rw [show a.seedScreen R hr (2*t) W = screen a R hr hd t l w from rfl,he]
    exact Nat.add_eq_left.mpr hbits
  rw [hcursor] at hu
  obtain ⟨g,hg,hrep⟩ := hu.rename _ (PairDrawMachine.low_inj _) f rfl
  have hu33' : g 33 = _ := (congrFun hrep 33).trans hu33
  have hg36 := (hg.frame 36 (OrdinaryPrefixMachine.outer_frame _ _ _ (by decide))).trans
    (show f 36 = saved by simp [f,setup,opsRun,Op.apply,h0,Data.right])
  have hg37 := (hg.frame 37 (OrdinaryPrefixMachine.outer_frame _ _ _ (by decide))).trans
    (show f 37 = Data.unary cap by simp [f,setup,opsRun,Op.apply,h1])
  let out := opsRun OrdinaryPrefixMachine.finish g
  have ho : Exec (opsCode OrdinaryPrefixMachine.finish) g out 9 := opsCode_exec ..
  have hrun := BlockExec.seq (.base (.pure hf i)) (BlockExec.seq hg (.base (.pure ho i)))
  change _ = liveMask a (Model.run h (fun _ => false) (screen a R hr hd t l w) i).value at hu33'
  rw [he] at hu33'
  refine ⟨out,1+19+(1+c+9),?_,?_,by simp [out,OrdinaryPrefixMachine.finish,opsRun,Op.apply,hu33',hg36],by simp [out,OrdinaryPrefixMachine.finish,opsRun,Op.apply,hg37],rfl⟩
  · simpa only [← show screen a R hr hd t l w = a.seedScreen R hr (2*t) W from rfl,he] using hrun
  · have hm := SampledColumnsMachine.card_bound a R hr false
    have hh := Nat.mul_le_mul_right (SeedScreenMachine.oneBudget n a.edges.length a.width l) hm
    unfold SeedScreenMachine.budget at hc ⊢; omega

theorem block_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (hd : 0 < a.width)
    (hp : (padding n a.width).Nonempty) (k l N t cap i q : ℕ) (h : Hidden G) (tape : ℕ → Fin 2)
    (s args : Store 49) (hin : Args a R k (l+1) N args) (hctx : Context args s) (hcap : s 1 = Data.unary cap)
    (harcs : args 47 = SplitMachine.arcs a) :
    let b := SeedDraw.seeded a R hd hp k l N
    let v := b.path tape cap i
    let result := fun w => Model.run h (fun _ => false) (screen a R hr hd t l w) 0
    ∃ out c, BlockExec (Repair.graph G) (fun z => z.answer (Repair.hidden h)) tape 0 1 13 block s i q out v.next
      (q+(v.value.map fun w => (result w.1).queries).getD 0) c ∧ c ≤ budget n a.edges.length a.width k l N cap ∧
      out 1 = Data.unary v.cap ∧ out 2 = Data.bit v.value.isSome ∧
      ∀ w, v.value = some w → out 0 =
        .pair (liveMask a (result w.1).value) ((passes a R hd hp k (l+1) N).encode w.2) := by
  let b := SeedDraw.seeded a R hd hp k l N
  let v := b.path tape cap i
  have ok := SeedDraw.seeded_checked a R hr hd hp k l N args hin
  obtain ⟨g,c,hg,hc,hgctx,_,hg1,hg2,hg0⟩ := ok.physical tape cap i s hctx hcap
  change g 2 = Data.bit v.value.isSome at hg2
  change c ≤ costBound n a.edges.length a.width k (l+1) N cap at hc
  have he : BlockExec (Repair.graph G) (fun z => z.answer (Repair.hidden h)) tape 0 1 13
      (.base sampler) s i q g v.next q c := BlockExec.base hg
  cases hv : v.value with
  | none =>
    have hnil : g 2 = .nil := by simpa [hv,Data.bit] using hg2
    refine ⟨g,1+c+2,?_,by unfold budget; omega,hg1,hg2,?_⟩
    · simp only [← show v = (SeedDraw.seeded a R hd hp k l N).path tape cap i from rfl,hv,Option.map_none,Option.getD_none,Nat.add_zero]
      exact BlockExec.seq he (BlockExec.branch_nil hnil (.base (.pure (Exec.skip g) _)))
    · change ∀ w, v.value = some w → _
      simp [hv]
  | some w =>
    have hok : g 2 = Data.bit true := by simpa [hv] using hg2
    obtain ⟨out,d,ho,hc',h0,h1,h2⟩ := screened_exec a R hr hd k l N t v.cap v.next q h tape w.1
      ((passes a R hd hp k (l+1) N).encode w.2) g args hin hgctx harcs (hg0 w hv) hg1
    refine ⟨out,1+c+(1+d),?_,by unfold budget; omega,h1,?_,?_⟩
    · simp only [← show v = (SeedDraw.seeded a R hd hp k l N).path tape cap i from rfl,hv,Option.map_some,Option.getD_some]
      exact BlockExec.seq he (BlockExec.branch_pair hok ho)
    · change out 2 = Data.bit v.value.isSome; simpa [hv] using h2
    · intro z hz; obtain rfl := Option.some.inj (hv.symm.trans hz); exact h0

end OptimalSorting.SeedPrefixMachine
