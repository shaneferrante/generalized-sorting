import OptimalSorting.WitnessFilterRAM
import OptimalSorting.SeedPrefixRAM

namespace OptimalSorting.FirstWitnessMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine PairDrawMachine PairSampling SamplerPairMachine SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

def setup : List (Op 49) := [.copy 36 0,.copy 37 1,.left 30 0,.right 3 0,.left 25 3,
  .copy 26 46,.copy 27 41,.copy 28 38,.copy 31 47]
def selectBlock : Block 49 := .seq (.base (.pure (opsCode setup)))
  (.seq (WitnessFilterMachine.pass.rename (PairDrawMachine.low (by decide))) (.base (.pure (opsCode OrdinaryPrefixMachine.finish))))
def append (screen : Block 49) : Block 49 := .seq screen (.branch 2 (.base (.pure .skip)) selectBlock)

abbrev Draws (a : Incidences.Array G) (A : Finset ℕ) (k l N : ℕ) := OrdinaryPrefixMachine.Draws a A k l N

def visits (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (hd : 0<a.width)
    (quota : ℕ) {k l N : ℕ} (w : Draws a A k l N) (h : Hidden G) :=
  ((WitnessFilterMachine.samples w.2.1.2).map (WitnessFilterMachine.charge (a.layout R hr false quota) h R
    (a.columnSlot R hr false quota) (WitnessFilterMachine.maskFamily a A false hd w.2.1.1))).sum

def witnesses (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (hd : 0<a.width)
    (quota t : ℕ) {k l N : ℕ} (w : Draws a A k l N) (h : Hidden G) :=
  WitnessFilterMachine.selected a A R hr false quota t hd w.2.1.1 w.2.1.2 h

def packet (a : Incidences.Array G) (A R : Finset ℕ) (hd : 0<a.width) (hp : (padding n a.width).Nonempty)
    {k l N : ℕ} (w : Draws a A k l N) := Data.pair (liveMask a R) ((passes a A hd hp k l N).encode w.2)

def output (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (quota t : ℕ) {k l N : ℕ} (w : Draws a A k l N) (h : Hidden G) :=
  Data.pair (Data.list ((sortRows (witnesses a A R hr hd quota t w h)).map Data.unary)) (packet a A R hd hp w)

theorem select_exec (a : Incidences.Array G) (A R : Finset ℕ) (ha : A⊆a.allSlots) (hR : R⊆A) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N quota t cap : ℕ) (w : Draws a A k l N)
    (h : Hidden G) (tape : ℕ → Fin 2) (i q : ℕ) (s args : Store 49)
    (hin : Args a A k l N args) (ctx : Context args s) (ht : args 46 = Data.unary t) (harcs : args 47 = SplitMachine.arcs a)
    (h0 : s 0 = packet a A R hd hp w) (h1 : s 1 = Data.unary cap) :
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 selectBlock s i q out i
      (q+visits a A R (hR.trans ha) hd quota w h) c ∧ c ≤ WitnessFilterMachine.passBudget n a.edges.length a.width t k N + 30 ∧
      out 0 = output a A R (hR.trans ha) hd hp quota t w h ∧ out 1 = Data.unary cap ∧ out 2 = Data.bit true := by
  let d := opsRun setup s
  have he : Exec (opsCode setup) s d 19 := opsCode_exec ..
  have hh : WitnessFilterMachine.PassInputs a A R false t w.2.1.1 w.2.1.2 (d ∘ PairDrawMachine.low (by decide)) := by
    constructor
    · change d 25 = _
      simp [d,setup,opsRun,Op.apply,h0,packet,passes,pair,PairSampling.pass,PairSampling.columns,PairSampling.witnesses,
        Data.left,Data.right]
    · simpa [d,setup,opsRun,Op.apply,PairDrawMachine.low,Function.comp_apply] using (ctx 46 (by decide) (by decide)).trans ht
    · simpa [d,setup,opsRun,Op.apply,PairDrawMachine.low,Function.comp_apply] using (ctx 41 (by decide) (by decide)).trans hin.width
    · simpa [d,setup,opsRun,Op.apply,PairDrawMachine.low,Function.comp_apply] using (ctx 38 (by decide) (by decide)).trans hin.col
    · simp [d,setup,opsRun,Op.apply,PairDrawMachine.low,Function.comp_apply,h0,packet,Data.left]
    · simpa [d,setup,opsRun,Op.apply,PairDrawMachine.low,Function.comp_apply] using (ctx 47 (by decide) (by decide)).trans harcs
  obtain ⟨u,c,hu,hc,h33⟩ := WitnessFilterMachine.pass_exec a A R ha hR false quota t hd _ _ _ hh h tape i q
  obtain ⟨g,hg,rep⟩ := hu.rename _ (PairDrawMachine.low_inj _) d rfl
  have hg33 := (congrFun rep 33).trans h33
  have hg36 := (hg.frame 36 (OrdinaryPrefixMachine.outer_frame _ _ _ (by decide))).trans
    (show d 36 = packet a A R hd hp w by simp [d,setup,opsRun,Op.apply,h0])
  have hg37 := (hg.frame 37 (OrdinaryPrefixMachine.outer_frame _ _ _ (by decide))).trans
    (show d 37 = Data.unary cap by simp [d,setup,opsRun,Op.apply,h1])
  let out := opsRun OrdinaryPrefixMachine.finish g
  have ho : Exec (opsCode OrdinaryPrefixMachine.finish) g out 9 := opsCode_exec ..
  exact ⟨out,_,BlockExec.seq (.base (.pure he i)) (BlockExec.seq hg (.base (.pure ho i))),by omega,
    by simpa [out,OrdinaryPrefixMachine.finish,opsRun,Op.apply,hg36,output,witnesses] using
      congrArg (fun z => z.pair (packet a A R hd hp w)) hg33,
    by simp [out,OrdinaryPrefixMachine.finish,opsRun,Op.apply,hg37],rfl⟩

def totalCost (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width) (quota : ℕ)
    {k l N : ℕ} (screen : Draws a A k l N → Model.Run (Finset ℕ)) (sub : ∀ w, (screen w).value⊆A)
    (h : Hidden G) (w : Draws a A k l N) :=
  (screen w).queries + visits a A (screen w).value ((sub w).trans ha) hd quota w h

theorem append_exec (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N quota t cap : ℕ)
    (screen : Draws a A k l N → Model.Run (Finset ℕ)) (sub : ∀ w, (screen w).value⊆A)
    (v : Option (Draws a A k l N)) (b : Block 49) (s f args : Store 49) (hin : Args a A k l N args)
    (ctx : Context args f) (ht : args 46 = Data.unary t) (harcs : args 47 = SplitMachine.arcs a)
    (h : Hidden G) (tape : ℕ → Fin 2) (i j q c : ℕ)
    (prefixRun : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 b s i q f j
      (q+(v.map fun w => (screen w).queries).getD 0) c)
    (h1 : f 1 = Data.unary cap) (h2 : f 2 = Data.bit v.isSome)
    (h0 : ∀ w, v = some w → f 0 = packet a A (screen w).value hd hp w) :
    ∃ out u, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 (append b) s i q out j
      (q+(v.map (totalCost a A ha hd quota screen sub h)).getD 0) u ∧
      u ≤ c+WitnessFilterMachine.passBudget n a.edges.length a.width t k N+32 ∧ out 1 = Data.unary cap ∧
      out 2 = Data.bit v.isSome ∧ ∀ w, v = some w → out 0 = output a A (screen w).value ((sub w).trans ha) hd hp quota t w h := by
  cases v with
  | none => exact ⟨f,_,BlockExec.seq prefixRun (BlockExec.branch_nil h2 (.base (.pure (Exec.skip f) j))),
      by omega,h1,h2,by simp⟩
  | some w =>
    obtain ⟨out,u,ho,hu,hout,hcap,hok⟩ := select_exec a A _ ha (sub w) hd hp k l N quota t cap w h tape j _ f args hin ctx ht harcs (h0 w rfl) h1
    refine ⟨out,1+c+(1+u),?_,by omega,hcap,hok,?_⟩
    · simpa only [Option.map_some,Option.getD_some,totalCost,Nat.add_assoc] using BlockExec.seq prefixRun (BlockExec.branch_pair h2 ho)
    · rintro _ ⟨⟩; exact hout

end OptimalSorting.FirstWitnessMachine
