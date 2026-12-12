import OptimalSorting.PhysicalCellMachine

/-! The row scan used by the cross comparisons and both search traversals. -/
namespace OptimalSorting.RowScanMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM PhysicalCellMachine
variable {n : ℕ} {G : Graph n}

structure Tables (a : Incidences.Array G) (R : Finset ℕ) (rev : Bool) (y : ℕ) (s : Store 22) : Prop where
  rows : s 14 = SplitMachine.table a rev
  cols : s 15 = SplitMachine.table a (!rev)
  mask : s 16 = liveMask a R
  arcs : s 17 = SplitMachine.arcs a
  key : s 11 = Data.unary y

def low : Fin 14 → Fin 22 := Fin.castLE (by decide)
theorem low_inj : Function.Injective low := by decide

def next : List (Op 22) := [.left 10 18,.right 18 18,.copy 6 14,.copy 7 15,.copy 8 16,.copy 9 17]
def keep : Code 22 := .branch 2 .skip (.op (.pair 19 10 19))
def body : Block 22 := .seq (.base (.pure (opsCode next))) (.seq (probe.rename low) (.base (.pure keep)))
def loop : Block 22 := .loop 18 body

def hits (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool) (h : Hidden G)
    (y : ℕ) (rows : List ℕ) := rows.filter fun u => agrees h (a.physical R hr rev u y)

def requests (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (y : ℕ) (rows : List ℕ) := rows.countP fun u => (a.physical R hr rev u y).isSome

def rowBudget (n m : ℕ) := PhysicalCellMachine.scanBudget n m+2*n+36

theorem loop_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (h : Hidden G) (y : ℕ) (rows : List ℕ) (acc : List Data) (s : Store 22) (hin : Tables a R rev y s)
    (h18 : s 18 = Data.list (rows.map Data.unary)) (h19 : s 19 = Data.list acc)
    (tape : ℕ → Fin 2) (i q : ℕ) :
    ∃ t c, BlockExec (Repair.graph G) (fun z => z.answer (Repair.hidden h)) tape 0 1 13 loop
      s i q t i (q+requests a R hr rev y rows) c ∧ c ≤ rows.length*rowBudget n a.edges.length+1 ∧
      t 19 = Data.list (((hits a R hr rev h y rows).map Data.unary).reverse ++ acc) := by
  induction rows generalizing s acc q with
  | nil => exact ⟨s,1,BlockExec.loop_nil h18,by simp,by simpa [hits] using h19⟩
  | cons u us ih =>
    let d := opsRun next s
    have hd : Exec (opsCode next) s d 13 := opsCode_exec ..
    have hi' : Inputs a R rev u y (d ∘ low) := by
      constructor
      · simpa [d,next,opsRun,Op.apply,low,Function.comp_apply] using hin.rows
      · simpa [d,next,opsRun,Op.apply,low,Function.comp_apply] using hin.cols
      · simpa [d,next,opsRun,Op.apply,low,Function.comp_apply] using hin.mask
      · simpa [d,next,opsRun,Op.apply,low,Function.comp_apply] using hin.arcs
      · simp [d,next,opsRun,Op.apply,low,Function.comp_apply,h18,Data.list,Data.left]
      · exact (hd.frame 11 (by decide)).trans hin.key
    let z := a.physical R hr rev u y
    obtain ⟨b,c,hb,hc,_,hb2⟩ := probe_exec a R hr rev u y _ hi' h tape i q
    obtain ⟨f,hf,hrep⟩ := hb.rename _ low_inj d rfl
    have hf2 : f 2 = Data.bit (agrees h z) := (congrFun hrep 2).trans hb2
    have hf10 : f 10 = Data.unary u := (hf.frame 10 (by decide)).trans hi'.rowKey
    have hf19 := (hf.frame 19 (by decide)).trans ((hd.frame 19 (by decide)).trans h19)
    let saved := if agrees h z then Data.unary u :: acc else acc
    obtain ⟨g,hg,hg19⟩ : ∃ g, Exec keep f g 2 ∧ g 19 = Data.list saved := by
      cases hv : agrees h z with
      | false => exact ⟨f,Exec.branch_nil (by simpa [hv,Data.bit] using hf2) (Exec.skip f),by simpa [saved,hv] using hf19⟩
      | true => exact ⟨_,Exec.branch_pair (by simpa [hv,Data.bit] using hf2) (Exec.op (.pair 19 10 19) f),
          by simp [Op.apply,saved,hv,hf10,hf19,Data.list]⟩
    have he : BlockExec (Repair.graph G) (fun x => x.answer (Repair.hidden h)) tape 0 1 13 body s i q g i
        (q+(if z.isSome then 1 else 0)) (1+13+(1+c+2)) :=
      BlockExec.seq (.base (.pure hd _)) (BlockExec.seq hf (.base (.pure hg _)))
    have hgin : Tables a R rev y g := ⟨(he.frame 14 (by decide)).trans hin.rows,
      (he.frame 15 (by decide)).trans hin.cols,(he.frame 16 (by decide)).trans hin.mask,
      (he.frame 17 (by decide)).trans hin.arcs,(he.frame 11 (by decide)).trans hin.key⟩
    have hg18 : g 18 = Data.list (us.map Data.unary) := (hg.frame 18 (by decide)).trans
      ((hf.frame 18 (by decide)).trans (by simp [d,next,opsRun,Op.apply,h18,Data.list,Data.right]))
    obtain ⟨out,k,ho,hk,ho19⟩ := ih saved g hgin hg18 hg19 _
    have hh := BlockExec.loop_pair (r := (18 : Fin 22))
      (show s 18 = .pair (Data.unary u) (Data.list (us.map Data.unary)) from h18) he ho
    refine ⟨out,1+(1+13+(1+c+2))+k,?_,?_,?_⟩
    · simpa only [requests,List.countP_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,z] using hh
    · rw [List.length_cons,Nat.succ_mul us.length]; unfold rowBudget at *; omega
    · cases hv : agrees h z <;> simpa [hits,saved,← show z = a.physical R hr rev u y from rfl,hv] using ho19

def restoreRegs : Fin 5 → Fin 22 := ![0,20,1,19,21]
theorem restore_inj : Function.Injective restoreRegs := by decide
def scan : Block 22 := .seq (.base (.pure (opsCode [.clear 19,.clear 20]))) (.seq loop
  (.base (.pure (restoreLoop.rename restoreRegs))))

def budget (n m rows : ℕ) := rows*(rowBudget n m+6)+9

theorem scan_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (h : Hidden G) (y : ℕ) (rows : List ℕ) (s : Store 22) (hin : Tables a R rev y s)
    (h18 : s 18 = Data.list (rows.map Data.unary)) (tape : ℕ → Fin 2) (i q : ℕ) :
    ∃ t c, BlockExec (Repair.graph G) (fun z => z.answer (Repair.hidden h)) tape 0 1 13 scan
      s i q t i (q+requests a R hr rev y rows) c ∧ c ≤ budget n a.edges.length rows.length ∧
      t 20 = Data.list ((hits a R hr rev h y rows).map Data.unary) := by
  let ops : List (Op 22) := [.clear 19,.clear 20]
  let d := opsRun ops s
  have hd : Exec (opsCode ops) s d 5 := opsCode_exec ..
  have hd' : Tables a R rev y d := ⟨(hd.frame 14 (by decide)).trans hin.rows,(hd.frame 15 (by decide)).trans hin.cols,
    (hd.frame 16 (by decide)).trans hin.mask,(hd.frame 17 (by decide)).trans hin.arcs,(hd.frame 11 (by decide)).trans hin.key⟩
  obtain ⟨b,c,hb,hc,ho⟩ := loop_exec a R hr rev h y rows [] d hd' ((hd.frame 18 (by decide)).trans h18) rfl tape i q
  let data := (hits a R hr rev h y rows).map Data.unary
  obtain ⟨u,hu,_,hu1,_,_⟩ := restoreLoop_exec data.reverse [] (b ∘ restoreRegs)
    (by simpa [restoreRegs,data] using ho) (by simpa [restoreRegs,d,ops,opsRun,Op.apply,Data.list] using hb.frame 20 (by decide))
  obtain ⟨t,ht,hr'⟩ := hu.rename _ restore_inj b rfl
  refine ⟨t,_,BlockExec.seq (.base (.pure hd _)) (BlockExec.seq hb (.base (.pure ht _))),?_,
    by simpa [data] using (congrFun hr' 1).trans hu1⟩
  simp only [List.length_reverse,data,List.length_map]
  have hh : (hits a R hr rev h y rows).length ≤ rows.length := List.length_filter_le ..
  unfold budget; rw [Nat.mul_add]; omega

end OptimalSorting.RowScanMachine
