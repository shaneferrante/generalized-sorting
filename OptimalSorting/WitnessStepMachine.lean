import OptimalSorting.MaskTapeMachine

namespace OptimalSorting.WitnessStepMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open SampleCount CellScanMachine PhysicalCellMachine SparseMark SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (hr : r≤35) : Fin r → Fin 35 := Fin.castLE hr
theorem low_inj {r : ℕ} (hr : r≤35) : Function.Injective (low hr) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 35 => j.val) e)
def probeSetup : List (Op 35) := [.copy 6 28,.copy 8 30,.copy 9 31,.copy 10 34]
def maskSetup : List (Op 35) := [.copy 18 26,.copy 19 27,.copy 21 28,.copy 22 29,.copy 23 30,.copy 24 31]
def probe : Block 35 := .seq (.base (.pure (opsCode probeSetup))) (WitnessProbeMachine.code.rename (low (by decide)))
def mask : Block 35 := .seq (.base (.pure (opsCode maskSetup))) (MaskTapeMachine.code.rename (low (by decide)))
def mark : Code 35 := .seq (opsCode [.copy 0 34,.copy 1 33,.clear 2,.pair 2 2 2])
  (.seq (writeCode.rename (low (by decide))) (.op (.copy 33 1)))
def onBad : Block 35 := .seq mask (.branch 2 (.base (.pure mark)) (.base (.pure .skip)))
def code : Block 35 := .seq probe (.branch 12 (.base (.pure .skip)) (.branch 2 onBad (.base (.pure .skip))))

structure Inputs (a : Incidences.Array G) (R C : Finset ℕ) (rev : Bool) (t : ℕ) {k : ℕ}
    (w : ℕ → Tape k (Fin a.width)) (s : Store 35) : Prop where
  threshold : s 26 = Data.unary t
  width : s 27 = Data.unary a.width
  cols : s 28 = SplitMachine.table a (!rev)
  groups : s 29 = .pair (Data.list ((sortRows C).map Data.unary))
    (Data.list ((sortRows C).map fun y => OrdinaryMachine.tapeData (w y)))
  mask : s 30 = liveMask a R
  arcs : s 31 = SplitMachine.arcs a

theorem mark_exec (bs : List Bool) (j : ℕ) (s : Store 35) (h33 : s 33 = bitmap bs) (h34 : s 34 = Data.unary j) :
    ∃ out, Exec mark s out (14*j+21) ∧ out 33 = bitmap (set j bs) := by
  let d := opsRun [.copy 0 34,.copy 1 33,.clear 2,.pair 2 2 2] s
  have hd : Exec (opsCode [.copy 0 34,.copy 1 33,.clear 2,.pair 2 2 2]) s d 9 := opsCode_exec ..
  obtain ⟨u,hu,hu1⟩ := write_exec j bs (d ∘ low (by decide))
    (by simp [d,low,Function.comp_apply,opsRun,Op.apply,h34]) (by simp [d,low,Function.comp_apply,opsRun,Op.apply,h33]) rfl
  obtain ⟨g,hg,hrep⟩ := hu.rename _ (low_inj _) d rfl
  have hh := Exec.seq hd (Exec.seq hg (Exec.op (.copy 33 1) g))
  refine ⟨(Op.copy (33 : Fin 35) 1).apply g,?_,by simpa [Op.apply] using (congrFun hrep 1).trans hu1⟩
  convert hh using 1; omega

def extra (bad : Bool) (m : ℕ) := if bad then m else 0
def markBudget (n m D t k j : ℕ) := MaskTapeMachine.budget n m D t k + 14*j+39
def budget (n m D t k j : ℕ) := WitnessProbeMachine.budget n j + markBudget n m D t k j + 15

theorem mask_exec (a : Incidences.Array G) (R C : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (quota y t : ℕ) {k : ℕ} (w : ℕ → Tape k (Fin a.width)) (hy : y∈C) (hC : C ⊆ a.columns a.allSlots rev)
    (s : Store 35) (hin : Inputs a R C rev t w s) (h11 : s 11 = Data.unary y) (h : Hidden G)
    (tape : ℕ → Fin 2) (i q : ℕ) :
    let slots := a.columnSlot R hr rev quota y
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 mask s i q out i
      (q+(List.ofFn (w y)).countP fun z => (slots z).isSome) c ∧ c ≤ MaskTapeMachine.budget n a.edges.length a.width t k+14 ∧
      out 2 = Data.bit (decide (3*t*k ≤ 4*a.width*CrossCost.hits (Mask.badSet h slots) (w y))) := by
  let d := opsRun maskSetup s
  have hd : Exec (opsCode maskSetup) s d 13 := opsCode_exec ..
  have hh : MaskTapeMachine.Inputs a R C rev t w (d ∘ low (by decide)) := by
    constructor
    · simpa [d,maskSetup,opsRun,Op.apply,low,Function.comp_apply] using hin.threshold
    · simpa [d,maskSetup,opsRun,Op.apply,low,Function.comp_apply] using hin.width
    · simpa [d,maskSetup,opsRun,Op.apply,low,Function.comp_apply] using hin.cols
    · simpa [d,maskSetup,opsRun,Op.apply,low,Function.comp_apply] using hin.groups
    · simpa [d,maskSetup,opsRun,Op.apply,low,Function.comp_apply] using hin.mask
    · simpa [d,maskSetup,opsRun,Op.apply,low,Function.comp_apply] using hin.arcs
  obtain ⟨u,c,hu,hc,h2⟩ := MaskTapeMachine.code_exec a R C hr rev quota y t w hy hC _ hh
    ((hd.frame 11 (by decide)).trans h11) h tape i q
  obtain ⟨g,hg,rep⟩ := hu.rename _ (low_inj _) d rfl
  exact ⟨g,_,BlockExec.seq (.base (.pure hd i)) hg,by omega,(congrFun rep 2).trans h2⟩

set_option maxRecDepth 10000 in
theorem bad_exec (a : Incidences.Array G) (R C : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (quota y t j : ℕ) {k : ℕ} (w : ℕ → Tape k (Fin a.width)) (hy : y∈C) (hC : C ⊆ a.columns a.allSlots rev)
    (s : Store 35) (hin : Inputs a R C rev t w s) (h11 : s 11 = Data.unary y) (h : Hidden G)
    (bs : List Bool) (h33 : s 33 = bitmap bs) (h34 : s 34 = Data.unary j) (tape : ℕ → Fin 2) (i q : ℕ) :
    let slots := a.columnSlot R hr rev quota
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 onBad s i q out i
      (q+(List.ofFn (w y)).countP fun z => (slots y z).isSome) c ∧ c ≤ markBudget n a.edges.length a.width t k j ∧
      out 33 = bitmap (if negativeMask h slots t w y then set j bs else bs) := by
  obtain ⟨d,c,hd,hc,h2⟩ := mask_exec a R C hr rev quota y t w hy hC s hin h11 h tape i q
  let slots := a.columnSlot R hr rev quota
  let hits := CrossCost.hits (Mask.badSet h (slots y)) (w y)
  change d 2 = Data.bit (decide (3*t*k ≤ 4*a.width*hits)) at h2
  by_cases hh : 3*t*k ≤ 4*a.width*hits
  · have hp : d 2 = Data.bit true := by simpa only [show decide (3*t*k ≤ 4*a.width*hits) = true from decide_eq_true hh] using h2
    refine ⟨d,_,BlockExec.seq hd (BlockExec.branch_pair hp (.base (.pure (Exec.skip d) i))),by unfold markBudget; omega,?_⟩
    have hn : negativeMask h (a.columnSlot R hr rev quota) t w y = false := decide_eq_false (Nat.not_lt.mpr hh)
    simpa [hn] using (hd.frame 33 (by decide)).trans h33
  · have hp : d 2 = .nil := by simpa only [show decide (3*t*k ≤ 4*a.width*hits) = false from decide_eq_false hh] using h2
    obtain ⟨out,ho,ho33⟩ := mark_exec bs j d ((hd.frame 33 (by decide)).trans h33) ((hd.frame 34 (by decide)).trans h34)
    refine ⟨out,_,BlockExec.seq hd (BlockExec.branch_nil hp (.base (.pure ho i))),by unfold markBudget; omega,?_⟩
    have hn : negativeMask h (a.columnSlot R hr rev quota) t w y = true := decide_eq_true (Nat.lt_of_not_ge hh)
    simpa [hn] using ho33

theorem code_exec (a : Incidences.Array G) (R C : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (quota t j : ℕ) {k : ℕ} (w : ℕ → Tape k (Fin a.width)) (covered : a.columns R rev ⊆ C)
    (hC : C ⊆ a.columns a.allSlots rev) (s : Store 35) (hin : Inputs a R C rev t w s) (h : Hidden G)
    (bs : List Bool) (h33 : s 33 = bitmap bs) (h34 : s 34 = Data.unary j) (tape : ℕ → Fin 2) (i q : ℕ) :
    let p := a.layout R hr rev quota
    let z := p.slot R j
    let y := a.code (!rev) j
    let slots := a.columnSlot R hr rev quota
    let bad := Mask.bad h (p.slot R) j
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 code s i q out i
      (q+(if z.isSome then 1 else 0)+extra bad ((List.ofFn (w y)).countP fun z => (slots y z).isSome)) c ∧
      c ≤ budget n a.edges.length a.width t k j ∧
      out 33 = bitmap (if bad && negativeMask h slots t w y then set j bs else bs) := by
  let p := a.layout R hr rev quota
  let z := p.slot R j
  let d := opsRun probeSetup s
  have hd : Exec (opsCode probeSetup) s d 9 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,h12,h2,h11⟩ := WitnessProbeMachine.code_exec a R hr rev quota j (d ∘ low (by decide))
    (by simpa [d,probeSetup,opsRun,Op.apply,low,Function.comp_apply] using hin.cols)
    (by simpa [d,probeSetup,opsRun,Op.apply,low,Function.comp_apply] using hin.mask)
    (by simpa [d,probeSetup,opsRun,Op.apply,low,Function.comp_apply] using hin.arcs)
    (by simpa [d,probeSetup,opsRun,Op.apply,low,Function.comp_apply] using h34) h tape i q
  obtain ⟨b,hb,rep⟩ := hu.rename _ (low_inj _) d rfl
  have he : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 probe s i q b i
      (q+if z.isSome then 1 else 0) (1+9+c) := BlockExec.seq (.base (.pure hd i)) hb
  have hb12 := (congrFun rep 12).trans h12
  have hb2 := (congrFun rep 2).trans h2
  have hb33 := (he.frame 33 (by decide)).trans h33
  change b 12 = optionData (z.map arcValue) at hb12
  change b 2 = Data.bit (agrees h z) at hb2
  dsimp only
  cases hz : z with
  | none =>
    have hbad : Mask.bad h ((a.layout R hr rev quota).slot R) j = false := by simp [Mask.bad,← show z = (a.layout R hr rev quota).slot R j from rfl,hz]
    simp only [hbad,extra,Bool.false_eq_true,if_false,Nat.add_zero,Bool.false_and]
    exact ⟨b,_,BlockExec.seq he (BlockExec.branch_nil (by simpa [hz,optionData] using hb12) (.base (.pure (Exec.skip b) i))),
      by unfold budget; omega,hb33⟩
  | some pair =>
    obtain ⟨e,dir⟩ := pair
    have hp : b 12 = .pair (arcValue (e,dir)) .nil := by simpa [hz,optionData] using hb12
    by_cases hg : h.answer e = dir
    · have ha : b 2 = Data.bit true := by simpa [agrees,hg,hz] using hb2
      have hbad : Mask.bad h ((a.layout R hr rev quota).slot R) j = false := by simp [Mask.bad,← show z = (a.layout R hr rev quota).slot R j from rfl,hz,hg]
      simp only [hbad,extra,Bool.false_eq_true,if_false,Nat.add_zero,Bool.false_and]
      exact ⟨b,_,BlockExec.seq he (BlockExec.branch_pair hp (BlockExec.branch_pair ha (.base (.pure (Exec.skip b) i)))),
        by unfold budget; omega,hb33⟩
    · have ha : b 2 = .nil := by simpa [agrees,beq_eq_false_iff_ne.mpr hg,hz,Data.bit] using hb2
      have hbad : Mask.bad h ((a.layout R hr rev quota).slot R) j = true := by simp [Mask.bad,← show z = (a.layout R hr rev quota).slot R j from rfl,hz,hg]
      have hj : j∈R := by
        by_contra hj
        simp [z,p,SearchProgram.Layout.slot,hj] at hz
      have hin' : Inputs a R C rev t w b := ⟨(he.frame 26 (by decide)).trans hin.threshold,(he.frame 27 (by decide)).trans hin.width,
        (he.frame 28 (by decide)).trans hin.cols,(he.frame 29 (by decide)).trans hin.groups,
        (he.frame 30 (by decide)).trans hin.mask,(he.frame 31 (by decide)).trans hin.arcs⟩
      obtain ⟨out,v,ho,hv,ho33⟩ := bad_exec a R C hr rev quota _ t j w (covered (mem_image_of_mem _ hj)) hC b hin'
        ((congrFun rep 11).trans (h11 hj)) h bs hb33 ((he.frame 34 (by decide)).trans h34) tape i _
      simp only [hbad,extra,if_true,Bool.true_and]
      exact ⟨out,_,BlockExec.seq he (BlockExec.branch_pair hp (BlockExec.branch_nil ha ho)),by unfold budget; omega,ho33⟩

end OptimalSorting.WitnessStepMachine
