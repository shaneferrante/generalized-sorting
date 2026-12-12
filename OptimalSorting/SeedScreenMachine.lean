import OptimalSorting.SeedColumnMachine
import OptimalSorting.OrdinaryRAM

namespace OptimalSorting.SeedScreenMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open SampleCount PhysicalCellMachine SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

def readColumn : List (Op 35) := [.copy 18 29,.copy 19 26,.copy 20 27,.copy 21 28,.copy 23 33,
  .left 22 31,.right 31 31,.left 14 32,.right 32 32]
def evaluate := SeedColumnMachine.code.rename (OrdinaryMachine.low (by decide))
def body : Block 35 := .seq (.base (.pure (opsCode readColumn))) (.seq evaluate (.base (.pure (.op (.copy 33 23)))))
def loop : Block 35 := .loop 31 body
def code : Block 35 := .seq (.base (.pure (.op (.copy 33 27)))) loop

structure Inputs (a : Incidences.Array G) (R : Finset ℕ) (s : Store 35) : Prop where
  col : s 26 = SplitMachine.table a true
  mask : s 27 = liveMask a R
  arcs : s 28 = SplitMachine.arcs a
  row : s 29 = SplitMachine.table a false

def tapeData {D l : ℕ} (w : Array.SeedTape D l) := Data.list ((w.1::List.ofFn w.2).map fun z => Data.unary z.val)
def requests {D : ℕ} (slots : ℕ → Mask.Slots G (Fin D)) (draw : ℕ → Fin D) (ys : List ℕ) :=
  ys.countP fun y => (slots y (draw y)).isSome
def oneBudget (n m D l : ℕ) := SeedColumnMachine.budget n m D l + 23
def budget (n m D l cols : ℕ) := cols*oneBudget n m D l+3

theorem loop_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (quota : ℕ)
    {l : ℕ} (w : ℕ → Array.SeedTape a.width l) (h : Hidden G) (ys : List ℕ) (F : Finset ℕ)
    (s : Store 35) (hin : Inputs a R s) (h31 : s 31 = Data.list (ys.map Data.unary))
    (h32 : s 32 = Data.list (ys.map fun y => tapeData (w y))) (h33 : s 33 = liveMask a (a.afterSeeds R F w))
    (tape : ℕ → Fin 2) (i q : ℕ) :
    let slots := a.columnSlot R hr false quota
    let flags := fun y => Mask.bad h (slots y) (w y).1
    ∃ out c, BlockExec (Repair.graph G) (fun z => z.answer (Repair.hidden h)) tape 0 1 13 loop s i q out i
      (q+requests slots (fun y => (w y).1) ys) c ∧ c ≤ ys.length*oneBudget n a.edges.length a.width l+1 ∧
      out 33 = liveMask a (a.afterSeeds R (F ∪ ys.toFinset.filter (fun z => flags z)) w) := by
  let slots := a.columnSlot R hr false quota
  let flags := fun y => Mask.bad h (slots y) (w y).1
  induction ys generalizing s q F with
  | nil => exact ⟨s,1,BlockExec.loop_nil h31,by simp,by simpa using h33⟩
  | cons y ys ih =>
    let d := opsRun readColumn s
    have hd : Exec (opsCode readColumn) s d 19 := opsCode_exec ..
    have hh : SeedColumnMachine.Inputs a R y (d ∘ OrdinaryMachine.low (by decide)) := by
      constructor
      · simpa [d,readColumn,opsRun,Op.apply,OrdinaryMachine.low,Function.comp_apply] using hin.row
      · simpa [d,readColumn,opsRun,Op.apply,OrdinaryMachine.low,Function.comp_apply] using hin.col
      · simpa [d,readColumn,opsRun,Op.apply,OrdinaryMachine.low,Function.comp_apply] using hin.mask
      · simpa [d,readColumn,opsRun,Op.apply,OrdinaryMachine.low,Function.comp_apply] using hin.arcs
      · simp [d,readColumn,opsRun,Op.apply,OrdinaryMachine.low,Function.comp_apply,h31,Data.list,Data.left]
    obtain ⟨u,c,hu,hc,hu23⟩ := SeedColumnMachine.code_exec a R F hr quota y w h _ hh
      (by simp [d,readColumn,opsRun,Op.apply,OrdinaryMachine.low,Function.comp_apply,h32,Data.list,Data.left,tapeData])
      (by simpa [d,readColumn,opsRun,Op.apply,OrdinaryMachine.low,Function.comp_apply] using h33) tape i q
    obtain ⟨b,hb,hbr⟩ := hu.rename _ (OrdinaryMachine.low_inj _) d rfl
    let g := (Op.copy (33 : Fin 35) 23).apply b
    have hg : Exec (.op (.copy 33 23)) b g 1 := Exec.op _ _
    have hg33 : g 33 = _ := (show g 33 = b 23 from by simp [g,Op.apply]).trans ((congrFun hbr 23).trans hu23)
    have he := BlockExec.seq (.base (.pure hd i)) (BlockExec.seq hb (.base (.pure hg i)))
    have keep (j : Fin 35) (hj : 26 ≤ j.val) (hdj : j ∉ (opsCode readColumn).writes) (hgj : j ∉ (Code.op (Op.copy (33 : Fin 35) 23)).writes) : g j = s j :=
      (hg.frame j hgj).trans ((hb.frame j (OrdinaryMachine.rename_frame _ _ hj)).trans (hd.frame j hdj))
    have hin' : Inputs a R g := ⟨(keep 26 (by decide) (by decide) (by decide)).trans hin.col,
      (keep 27 (by decide) (by decide) (by decide)).trans hin.mask,(keep 28 (by decide) (by decide) (by decide)).trans hin.arcs,
      (keep 29 (by decide) (by decide) (by decide)).trans hin.row⟩
    obtain ⟨out,v,ho,hv,ho33⟩ := ih _ g hin'
      ((hg.frame 31 (by decide)).trans ((hb.frame 31 (OrdinaryMachine.rename_frame _ _ (by decide))).trans
        (by simp [d,readColumn,opsRun,Op.apply,h31,Data.list,Data.right])))
      ((hg.frame 32 (by decide)).trans ((hb.frame 32 (OrdinaryMachine.rename_frame _ _ (by decide))).trans
        (by simp [d,readColumn,opsRun,Op.apply,h32,Data.list,Data.right]))) hg33 _
    have hh := BlockExec.loop_pair (r := (31 : Fin 35))
      (show s 31 = .pair (Data.unary y) (Data.list (ys.map Data.unary)) from h31) he ho
    refine ⟨out,1+(1+19+(1+c+1))+v,?_,?_,?_⟩
    · simpa only [requests,List.countP_cons,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hh
    · simp only [List.length_cons,Nat.succ_mul,oneBudget] at hv ⊢; omega
    · change out 33 = liveMask a (a.afterSeeds R (F ∪ (y::ys).toFinset.filter (fun z => flags z)) w)
      change out 33 = liveMask a (a.afterSeeds R ((if flags y then insert y F else F) ∪ ys.toFinset.filter (fun z => flags z)) w) at ho33
      cases hy : flags y <;> simpa [hy,filter_insert] using ho33

theorem seed_requests {D : ℕ} (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (slots : ℕ → Mask.Slots G (Fin D))
    (draw : ℕ → Fin D) (ys : List ℕ) (S : Finset ℕ) :
    (run h bits (Array.seedColumns slots draw ys S) i).queries = requests slots draw ys := by
  induction ys generalizing S with
  | nil => rfl
  | cons y ys ih =>
    cases he : slots y (draw y) with
    | none => simp [Array.seedColumns,he,requests,ih]
    | some ea => obtain ⟨e,b⟩ := ea; simp [Array.seedColumns,he,Model.run,ih,requests,Nat.add_comm]

theorem code_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (quota : ℕ)
    {l : ℕ} (w : ℕ → Array.SeedTape a.width l) (h : Hidden G) (s : Store 35) (hin : Inputs a R s)
    (h31 : s 31 = Data.list ((sortRows (a.columns R false)).map Data.unary))
    (h32 : s 32 = Data.list ((sortRows (a.columns R false)).map fun y => tapeData (w y)))
    (bits : ℕ → Bool) (tape : ℕ → Fin 2) (i q : ℕ) :
    let z := run h bits (a.seedScreen R hr quota w) i
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13
      code s i q out (i+z.bits) (q+z.queries) c ∧
      c ≤ budget n a.edges.length a.width l (a.columns R false).card ∧ out 33 = liveMask a z.value := by
  let ys := sortRows (a.columns R false)
  let d := (Op.copy (33 : Fin 35) 27).apply s
  have hd : Exec (.op (.copy 33 27)) s d 1 := Exec.op _ _
  have hin' : Inputs a R d := ⟨(hd.frame 26 (by decide)).trans hin.col,(hd.frame 27 (by decide)).trans hin.mask,
    (hd.frame 28 (by decide)).trans hin.arcs,(hd.frame 29 (by decide)).trans hin.row⟩
  obtain ⟨out,c,ho,hc,ho33⟩ := loop_exec a R hr quota w h ys ∅ d hin'
    ((hd.frame 31 (by decide)).trans h31) ((hd.frame 32 (by decide)).trans h32)
    (by simp [d,Op.apply,Array.afterSeeds,hin.mask]) tape i q
  have hv := Array.seedColumns_run h bits i (a.columnSlot R hr false quota) (fun y => (w y).1) ys ∅
  have hq := seed_requests h bits i (a.columnSlot R hr false quota) (fun y => (w y).1) ys ∅
  simp only [Array.seedScreen,run_bind,Model.run,Nat.add_zero,← show ys = sortRows (a.columns R false) from rfl,hq,hv.1,hv.2.2]
  refine ⟨out,_,BlockExec.seq (.base (.pure hd i)) ho,?_,ho33⟩
  simp only [ys,sortRows,length_sort] at hc; unfold budget; omega

end OptimalSorting.SeedScreenMachine
