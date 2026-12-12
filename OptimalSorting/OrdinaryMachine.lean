import OptimalSorting.ColumnTestRAM
import OptimalSorting.DropKeyMachine

namespace OptimalSorting.OrdinaryMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open SampleCount PhysicalCellMachine
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (hr : r≤35) : Fin r → Fin 35 := Fin.castLE hr
theorem low_inj {r : ℕ} (hr : r≤35) : Function.Injective (low hr) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 35 => j.val) e)

def readColumn : List (Op 35) := [.copy 6 26,.copy 8 27,.copy 9 28,.copy 18 29,.copy 19 30,
  .left 10 31,.copy 34 10,.right 31 31,.left 14 32,.right 32 32]
def evaluate : Block 35 := (ColumnTestMachine.code 1 128).rename (low (by decide))

theorem rename_frame (b : Block 26) (j : Fin 35) (hj : 26 ≤ j.val) : j ∉ (b.rename (low (by decide))).writes := by
  rw [Block.rename_writes]
  rintro h
  obtain ⟨r,_,rfl⟩ := mem_image.mp h
  exact (Nat.not_le_of_gt r.isLt) hj

theorem eval_frame (j : Fin 35) (hj : 26 ≤ j.val) : j ∉ evaluate.writes :=
  rename_frame _ j hj

def dropSetup : List (Op 35) := [.copy 6 26,.copy 8 33,.copy 10 34]
def updateMask : Code 35 := .branch 2 .skip (.seq (opsCode dropSetup)
  (.seq (DropKeyMachine.code.rename (low (by decide))) (.op (.copy 33 13))))
def body : Block 35 := .seq (.base (.pure (opsCode readColumn))) (.seq evaluate (.base (.pure updateMask)))
def loop : Block 35 := .loop 31 body
def code : Block 35 := .seq (.base (.pure (.op (.copy 33 27)))) loop

structure Inputs (a : Incidences.Array G) (R : Finset ℕ) (t : ℕ) (s : Store 35) : Prop where
  col : s 26 = SplitMachine.table a true
  mask : s 27 = liveMask a R
  arcs : s 28 = SplitMachine.arcs a
  threshold : s 29 = Data.unary t
  width : s 30 = Data.unary a.width

def tapeData {D k : ℕ} (w : Tape k (Fin D)) := Data.list ((List.ofFn w).map fun z => Data.unary z.val)

def retained (a : Incidences.Array G) (R F : Finset ℕ) := R.filter fun j => a.code true j ∉ F

theorem update_exec (a : Incidences.Array G) (R F : Finset ℕ) (y : ℕ) (flag : Bool) (s : Store 35)
    (h2 : s 2 = Data.bit flag) (h26 : s 26 = SplitMachine.table a true) (h34 : s 34 = Data.unary y)
    (h33 : s 33 = liveMask a (retained a R F)) :
    ∃ out c, Exec updateMask s out c ∧ c ≤ DropKeyMachine.budget n a.edges.length+12 ∧
      out 33 = liveMask a (retained a R (if flag then insert y F else F)) := by
  cases flag with
  | false => exact ⟨s,_,Exec.branch_nil h2 (Exec.skip s),by omega,h33⟩
  | true =>
    let g := opsRun dropSetup s
    have hg : Exec (opsCode dropSetup) s g 7 := opsCode_exec ..
    obtain ⟨u,c,hu,hc,hu13⟩ := DropKeyMachine.code_exec a (retained a R F) true y (g ∘ low (by decide))
      (by simp [g,dropSetup,opsRun,Op.apply,Function.comp_apply,low,h26])
      (by simp [g,dropSetup,opsRun,Op.apply,Function.comp_apply,low,h33])
      (by simp [g,dropSetup,opsRun,Op.apply,Function.comp_apply,low,h34])
    obtain ⟨d,hd,hr⟩ := hu.rename _ (low_inj _) g rfl
    have he : ((retained a R F).filter fun j => a.code true j ≠ y) = retained a R (insert y F) := by
      ext j; simp [retained,and_comm,and_left_comm]
    exact ⟨_,_,Exec.branch_pair h2 (Exec.seq hg (Exec.seq hd (Exec.op (.copy 33 13) d))),
      by omega,by simpa [Op.apply,he] using (congrFun hr 13).trans hu13⟩

def requests {D k : ℕ} (slots : ℕ → Mask.Slots G (Fin D)) (w : ℕ → Tape k (Fin D)) (ys : List ℕ) :=
  (ys.map fun y => (List.ofFn (w y)).countP (fun z => (slots y z).isSome)).sum

def oneBudget (n m D t k : ℕ) := ColumnTestMachine.budget n m D t k 1 128 + DropKeyMachine.budget n m + 36

theorem loop_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (quota t : ℕ)
    {k : ℕ} (w : ℕ → Tape k (Fin a.width)) (h : Hidden G) (ys : List ℕ) (F : Finset ℕ)
    (s : Store 35) (hin : Inputs a R t s) (h31 : s 31 = Data.list (ys.map Data.unary))
    (h32 : s 32 = Data.list (ys.map fun y => tapeData (w y))) (h33 : s 33 = liveMask a (retained a R F))
    (tape : ℕ → Fin 2) (i q : ℕ) :
    let slots := a.columnSlot R hr false quota
    let flags := fun y => Array.flagBit h (slots y) t (w y)
    ∃ out c, BlockExec (Repair.graph G) (fun z => z.answer (Repair.hidden h)) tape 0 1 13 loop s i q out i
      (q+requests slots w ys) c ∧ c ≤ ys.length*oneBudget n a.edges.length a.width t k+1 ∧
      out 33 = liveMask a (retained a R (F ∪ ys.toFinset.filter (fun z => flags z))) := by
  let slots := a.columnSlot R hr false quota
  let flags := fun y => Array.flagBit h (slots y) t (w y)
  induction ys generalizing s q F with
  | nil => exact ⟨s,1,BlockExec.loop_nil h31,by simp,by simpa using h33⟩
  | cons y ys ih =>
    let d := opsRun readColumn s
    have hd : Exec (opsCode readColumn) s d 21 := opsCode_exec ..
    have hd10 : d 10 = Data.unary y := by simp [d,readColumn,opsRun,Op.apply,h31,Data.list,Data.left]
    have hd34 : d 34 = Data.unary y := by simp [d,readColumn,opsRun,Op.apply,h31,Data.list,Data.left]
    have hh : ColumnTestMachine.Inputs a R false y t (List.ofFn (w y)) (d ∘ low (by decide)) := by
      constructor
      · simpa [d,readColumn,opsRun,Op.apply,low,Function.comp_apply] using hin.col
      · simpa [d,readColumn,opsRun,Op.apply,low,Function.comp_apply] using hin.mask
      · simpa [d,readColumn,opsRun,Op.apply,low,Function.comp_apply] using hin.arcs
      · exact hd10
      · simp [d,readColumn,opsRun,Op.apply,low,Function.comp_apply,h32,Data.list,Data.left,tapeData]
      · simpa [d,readColumn,opsRun,Op.apply,low,Function.comp_apply] using hin.threshold
      · simpa [d,readColumn,opsRun,Op.apply,low,Function.comp_apply] using hin.width
    obtain ⟨u,c,hu,hc,hu2⟩ := ColumnTestMachine.code_exec a R hr false quota y t 1 128 _ h _ hh tape i q
    obtain ⟨b,hb,hbr⟩ := hu.rename _ (low_inj _) d rfl
    have hb2 : b 2 = Data.bit (flags y) := by
      simpa [flags,slots,Array.flagBit,Mask.count_hits] using (congrFun hbr 2).trans hu2
    obtain ⟨g,l,hg,hl,hg33⟩ := update_exec a R F y (flags y) b hb2
      ((hb.frame 26 (eval_frame _ (by decide))).trans ((hd.frame 26 (by decide)).trans hin.col))
      ((hb.frame 34 (eval_frame _ (by decide))).trans hd34)
      ((hb.frame 33 (eval_frame _ (by decide))).trans ((hd.frame 33 (by decide)).trans h33))
    have he : BlockExec (Repair.graph G) (fun z => z.answer (Repair.hidden h)) tape 0 1 13 body s i q g i
        (q+(List.ofFn (w y)).countP (fun z => (slots y z).isSome)) (1+21+(1+c+l)) :=
      BlockExec.seq (.base (.pure hd i)) (BlockExec.seq hb (.base (.pure hg i)))
    have preserved (j : Fin 35) (hj : 26 ≤ j.val) (hdj : j ∉ (opsCode readColumn).writes)
        (hgj : j ∉ updateMask.writes) : g j = s j :=
      (hg.frame j hgj).trans ((hb.frame j (eval_frame j hj)).trans (hd.frame j hdj))
    have hin' : Inputs a R t g :=
      ⟨(preserved 26 (by decide) (by decide) (by decide)).trans hin.col,
       (preserved 27 (by decide) (by decide) (by decide)).trans hin.mask,
       (preserved 28 (by decide) (by decide) (by decide)).trans hin.arcs,
       (preserved 29 (by decide) (by decide) (by decide)).trans hin.threshold,
       (preserved 30 (by decide) (by decide) (by decide)).trans hin.width⟩
    obtain ⟨out,v,ho,hv,ho33⟩ := ih _ g hin'
      ((hg.frame 31 (by decide)).trans ((hb.frame 31 (eval_frame _ (by decide))).trans
        (by simp [d,readColumn,opsRun,Op.apply,h31,Data.list,Data.right])))
      ((hg.frame 32 (by decide)).trans ((hb.frame 32 (eval_frame _ (by decide))).trans
        (by simp [d,readColumn,opsRun,Op.apply,h32,Data.list,Data.right]))) hg33 _
    have hh := BlockExec.loop_pair (r := (31 : Fin 35))
      (show s 31 = .pair (Data.unary y) (Data.list (ys.map Data.unary)) from h31) he ho
    refine ⟨out,1+(1+21+(1+c+l))+v,?_,?_,?_⟩
    · simpa only [requests,List.map_cons,List.sum_cons,Nat.add_assoc,slots] using hh
    · simp only [List.length_ofFn] at hc
      rw [List.length_cons,Nat.succ_mul]; unfold oneBudget at *; omega
    · change out 33 = liveMask a (retained a R (F ∪ (y::ys).toFinset.filter (fun z => flags z)))
      change out 33 = liveMask a (retained a R ((if flags y then insert y F else F) ∪ ys.toFinset.filter (fun z => flags z))) at ho33
      cases hy : flags y <;> simpa [hy,filter_insert] using ho33

end OptimalSorting.OrdinaryMachine
