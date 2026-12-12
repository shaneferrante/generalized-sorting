import OptimalSorting.MaskedPassMachine
import OptimalSorting.FirstWitnessRAM

namespace OptimalSorting.PairedPassMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine SearchProgram.Layout PairSampling FirstWitnessMachine
variable {n : ℕ} {G : Graph n}

def low : Fin 54 → Fin 63 := Fin.castLE (by decide)
theorem low_inj : Function.Injective low := by decide
structure Inputs (a : Incidences.Array G) (A R : Finset ℕ) (hd : 0<a.width) (hp : (padding n a.width).Nonempty)
    (quota t K : ℕ) {k l N : ℕ} (w : Draws a A k l N) (s : Store 63) : Prop where
  rows : s 54 = SplitMachine.table a false
  cols : s 55 = SplitMachine.table a true
  arcs : s 56 = SplitMachine.arcs a
  width : s 57 = Data.unary a.width
  threshold : s 58 = Data.unary t
  quotaVal : s 59 = Data.unary quota
  cap : s 60 = Data.unary K
  mask : s 61 = liveMask a R
  passes : s 62 = (PairSampling.passes a A hd hp k l N).encode w.2

def setup (rev : Bool) : List (Op 63) :=
  [if rev then .right 43 62 else .left 43 62,.copy 41 57,.copy 42 58,
   .copy 48 (if rev then 55 else 54),.copy 49 (if rev then 54 else 55),
   if rev then .left 50 47 else .copy 50 61,.copy 51 56,.copy 52 59,.copy 53 60]
def pass (rev : Bool) : Block 63 := .seq (.base (.pure (opsCode (setup rev)))) (MaskedPassMachine.code.rename low)
def code : Block 63 := .seq (pass false) (.branch 47 (.base (.pure .skip)) (pass true))
def budget (n m D t k N quota : ℕ) := 2*MaskedPassMachine.budget n m D t k N quota+42

def first (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (hd : 0<a.width) (quota t K : ℕ) {k l N : ℕ}
    (w : Draws a A k l N) (h : Hidden G) :=
  MaskedPassMachine.reported a A R hr false quota t K hd w.2.1.1 w.2.1.2 h

def outcome (a : Incidences.Array G) (A R : Finset ℕ) (hr : R⊆a.allSlots) (hd : 0<a.width) (quota t K : ℕ) {k l N : ℕ}
    (w : Draws a A k l N) (h : Hidden G) : Model.Run (Option (Finset ℕ)) :=
  let z := first a A R hr hd quota t K w h
  match z.value with
  | none => ⟨none,z.queries,0⟩
  | some x =>
    let U := a.remainder R false quota x
    let hU := (a.remainder_subset R false quota x).trans hr
    let tail := MaskedPassMachine.outcome a A U hU true quota t K hd w.2.2.1 w.2.2.2 h
    ⟨tail.value,z.queries+tail.queries,0⟩

theorem source_run (a : Incidences.Array G) (A R : Finset ℕ) (ha : A⊆a.allSlots) (hR : R⊆A)
    (hd : 0<a.width) (hp : (padding n a.width).Nonempty) (quota t K : ℕ) {k l N : ℕ} (w : Draws a A k l N)
    (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    Model.run h bits (a.sampledPair (R∩A) (padding n a.width) (inter_subset_right.trans ha) quota t K
      (Array.blankTape _ k hd) ((passes a A hd hp k l N).interpret w.2)) i = outcome a A R (hR.trans ha) hd quota t K w h := by
  let hr := hR.trans ha
  have eqset (U V : Finset ℕ) (hu : U⊆a.allSlots) (hv : V⊆a.allSlots) (eq : U=V) :
      a.sampledPair U (padding n a.width) hu quota t K (Array.blankTape _ k hd) ((passes a A hd hp k l N).interpret w.2) =
      a.sampledPair V (padding n a.width) hv quota t K (Array.blankTape _ k hd) ((passes a A hd hp k l N).interpret w.2) := by subst V; rfl
  rw [eqset (R∩A) R _ hr (inter_eq_left.mpr hR)]
  let m := a.masked R (padding n a.width) hr false quota t K (WitnessFilterMachine.maskFamily a A false hd w.2.1.1)
    (fun x => WitnessMachine.item n a.width (w.2.1.2 x))
  let cont : Option Report → Model.Program G (Option (Finset ℕ)) := fun
    | none => .done none
    | some x =>
      let U := a.remainder R false quota x
      (a.masked U (padding n a.width) ((a.remainder_subset ..).trans hr) true quota t K (WitnessFilterMachine.maskFamily a A true hd w.2.2.1)
        (fun j => WitnessMachine.item n a.width (w.2.2.2 j))).bind fun y => .done (y.map (a.remainder U true quota))
  have he : Model.run h bits (a.sampledPair R (padding n a.width) hr quota t K (Array.blankTape _ k hd)
      ((passes a A hd hp k l N).interpret w.2)) i = Model.run h bits (m.bind cont) i := by
    congr 1; unfold Array.sampledPair Array.pair
    congr 1; funext x; cases x with
    | none => rfl
    | some x =>
      dsimp only [cont]; congr 1; funext y; cases y <;> rfl
  rw [he,Model.run_bind]
  have hm : Model.run h bits m i = first a A R hr hd quota t K w h := MaskedPassMachine.reported_run .. 
  rw [hm]
  change _ = outcome a A R hr hd quota t K w h
  dsimp only [outcome]
  cases hv : (first a A R hr hd quota t K w h).value with
  | none => simp [cont,Model.run,first,MaskedPassMachine.reported]
  | some x =>
    let U := a.remainder R false quota x
    have hU : U⊆a.allSlots := (a.remainder_subset ..).trans hr
    have hbits : (first a A R hr hd quota t K w h).bits = 0 := rfl
    simp only [cont,hbits,Nat.add_zero,Model.run_bind,MaskedPassMachine.reported_run,Model.run,Nat.zero_add]
    rfl

set_option maxRecDepth 30000 in
theorem code_exec (a : Incidences.Array G) (A R : Finset ℕ) (ha : A⊆a.allSlots) (hR : R⊆A) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (quota t K : ℕ) {k l N : ℕ} (w : Draws a A k l N) (h : Hidden G)
    (s : Store 63) (hs : Inputs a A R hd hp quota t K w s) (tape : ℕ → Fin 2) (i q : ℕ) :
    let z := outcome a A R (hR.trans ha) hd quota t K w h
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 code s i q out i (q+z.queries) c ∧
      c≤budget n a.edges.length a.width t k N quota ∧ out 47 = SearchPassMachine.encode a z.value := by
  let hr := hR.trans ha
  let z := first a A R hr hd quota t K w h
  let d := opsRun (setup false) s
  have hd' : Exec (opsCode (setup false)) s d 19 := opsCode_exec ..
  have hh : MaskedPassMachine.Inputs a A R false quota t K w.2.1.1 w.2.1.2 (d ∘ low) := by
    constructor <;> simp [d,setup,opsRun,Op.apply,Function.comp_apply,low,hs.width,hs.threshold,hs.passes,
      hs.rows,hs.cols,hs.mask,hs.arcs,hs.quotaVal,hs.cap,passes,PairSampling.pair,PairSampling.pass,columns,PairSampling.witnesses,Data.left]
  obtain ⟨v,c,hv,hc,v47⟩ := MaskedPassMachine.code_exec a A R ha hR false quota t K hd _ _ h _ hh tape i q
  obtain ⟨g,hg,r⟩ := hv.rename _ low_inj d rfl
  have he : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 (pass false) s i q g i (q+z.queries) _ :=
    BlockExec.seq (.base (.pure hd' i)) hg
  have g47 : g 47 = SearchPassMachine.encode a (z.value.map (a.remainder R false quota)) := (congrFun r 47).trans v47
  dsimp only [outcome,← show z = first a A R hr hd quota t K w h from rfl]
  cases hx : z.value with
  | none =>
    have hn : g 47 = .nil := by simpa [hx,SearchPassMachine.encode,Option.elim] using g47
    exact ⟨g,_,BlockExec.seq he (BlockExec.branch_nil hn (.base (.pure (Exec.skip g) i))),by unfold budget; omega,hn⟩
  | some x =>
    let U := a.remainder R false quota x
    have hU := (a.remainder_subset R false quota x).trans hR
    have g47' : g 47 = .pair (liveMask a U) .nil := by simpa [hx,U,SearchPassMachine.encode,Option.elim] using g47
    let b := opsRun (setup true) g
    have hb : Exec (opsCode (setup true)) g b 19 := opsCode_exec ..
    have keep (j : Fin 63) (hj : 54≤j.val) : g j = s j := by
      apply he.frame
      have hsetup : ∀ j : Fin 63, 54≤j.val → j∉(opsCode (setup false)).writes := by decide
      have hlow : j∉(MaskedPassMachine.code.rename low).writes := by rw [Block.rename_writes]; rintro hmem; obtain ⟨u,_,rfl⟩ := mem_image.mp hmem; exact (Nat.not_le_of_gt u.isLt) hj
      simp [pass,Block.writes,hsetup _ hj,hlow,RandomRAM.Block.writes]
    have inputs : MaskedPassMachine.Inputs a A U true quota t K w.2.2.1 w.2.2.2 (b ∘ low) := by
      constructor <;> simp [b,setup,opsRun,Op.apply,Function.comp_apply,low,keep _ (by decide : 54≤(54:Fin 63).val),
        keep 55 (by decide),keep 56 (by decide),keep 57 (by decide),keep 58 (by decide),keep 59 (by decide),keep 60 (by decide),keep 62 (by decide),
        hs.width,hs.threshold,hs.passes,hs.rows,hs.cols,hs.arcs,hs.quotaVal,hs.cap,g47',passes,PairSampling.pair,PairSampling.pass,columns,PairSampling.witnesses,Data.right,Data.left]
    obtain ⟨v,l,hv,hl,v47⟩ := MaskedPassMachine.code_exec a A U ha hU true quota t K hd _ _ h _ inputs tape i (q+z.queries)
    obtain ⟨out,ho,r⟩ := hv.rename _ low_inj b rfl
    have hpass : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 (pass true) g i (q+z.queries) out i _ _ :=
      BlockExec.seq (.base (.pure hb i)) ho
    refine ⟨out,1+(1+19+c)+(1+(1+19+l)),?_,by unfold budget; omega,(congrFun r 47).trans v47⟩
    simpa only [Nat.add_assoc] using BlockExec.seq he (BlockExec.branch_pair (a := .base (.pure .skip)) g47' hpass)

end OptimalSorting.PairedPassMachine
