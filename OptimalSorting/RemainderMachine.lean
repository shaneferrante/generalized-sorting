import OptimalSorting.RemainderCellMachine

namespace OptimalSorting.RemainderMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine
open PhysicalCellMachine CellScanMachine SearchProgram.Layout TraversalStepMachine SparseMark
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤40) : Fin r → Fin 40 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤40) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 40 => j.val) e)
def next : List (Op 40) := [.left 30 34,.right 34 34,.left 31 35,.right 35 35,.left 32 36,.right 36 36]
def body : Code 40 := .seq (opsCode next) (.seq (RemainderCellMachine.code.rename (low (by decide))) (.op (.pair 37 33 37)))
def loop : Code 40 := .loop 34 body

theorem inputs_frame {a : Incidences.Array G} {R : Finset ℕ} {rev : Bool} {q : ℕ} {r : Report} {s out : Store 40}
    (hs : RemainderCellMachine.Inputs a R rev q r (s ∘ low (by decide))) (he : ∀ j : Fin 40, 24≤j.val → j.val≤29 → out j = s j) :
    RemainderCellMachine.Inputs a R rev q r (out ∘ low (by decide)) := by
  obtain ⟨bs,hbs,hlen,rep⟩ := hs.selected
  exact ⟨(he 24 (by decide) (by decide)).trans hs.rows,(he 25 (by decide) (by decide)).trans hs.cols,
    (he 26 (by decide) (by decide)).trans hs.live,(he 27 (by decide) (by decide)).trans hs.labels,
    ⟨bs,(he 28 (by decide) (by decide)).trans hbs,hlen,rep⟩,(he 29 (by decide) (by decide)).trans hs.quotaVal⟩

set_option maxRecDepth 30000 in
private theorem keeps : ∀ j : Fin 40, 24≤j.val → j.val≤29 → j∉body.writes := by decide

set_option maxRecDepth 30000 in
theorem loop_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (q : ℕ) (r : Report)
    (bounds : RemainderCellMachine.labelBounds (B n a.edges.length) a.edges.length r) (xs : List ℕ) (valid : xs.toFinset⊆a.allSlots)
    (acc : List Data) (s : Store 40) (hin : RemainderCellMachine.Inputs a R rev q r (s ∘ low (by decide)))
    (h34 : s 34 = listData (fun j => Data.unary (a.code rev j)) xs) (h35 : s 35 = listData (fun j => Data.unary (a.code (!rev) j)) xs)
    (h36 : s 36 = listData (fun j => Data.bit (decide (j∈R))) xs) (h37 : s 37 = Data.list acc) :
    let outBit := fun j => Data.bit (decide (j∈a.remainder R rev q r))
    ∃ out c, Exec loop s out c ∧ c≤xs.length*(RemainderCellMachine.budget n a.edges.length r.labels.length+17)+1 ∧
      out 37 = Data.list ((xs.map outBit).reverse++acc) := by
  induction xs generalizing s acc with
  | nil => exact ⟨s,_,Exec.loop_nil h34,by simp,by simpa using h37⟩
  | cons j js ih =>
    let d := opsRun next s
    have hd : Exec (opsCode next) s d 13 := opsCode_exec ..
    have save : ∀ k : Fin 40, 24≤k.val → k.val≤29 → k∉(opsCode next).writes := by decide
    obtain ⟨u,c,hu,hc,u33⟩ := RemainderCellMachine.code_exec a R hr rev q j (valid (by simp)) r bounds (d ∘ low (by decide))
      (inputs_frame hin (fun k h h' => hd.frame k (save k h h')))
      (by simp [d,next,opsRun,Op.apply,Function.comp_apply,low,h34,listData,Data.list,Data.left])
      (by simp [d,next,opsRun,Op.apply,Function.comp_apply,low,h35,listData,Data.list,Data.left])
      (by simp [d,next,opsRun,Op.apply,Function.comp_apply,low,h36,listData,Data.list,Data.left])
    obtain ⟨g,hg,rr⟩ := hu.rename _ (low_inj _) d rfl
    let b := (Op.pair (37 : Fin 40) 33 37).apply g
    have hb : Exec (.op (.pair 37 33 37)) g b 1 := Exec.op _ _
    have he : Exec body s b _ := Exec.seq hd (Exec.seq hg hb)
    have tail := Exec.seq hg hb
    let bit := Data.bit (decide (j∈a.remainder R rev q r))
    obtain ⟨out,k,ho,hk,hout⟩ := ih (fun x hx => valid (by simp [List.mem_toFinset.mp hx])) (bit::acc) b
      (inputs_frame hin (fun k h h' => he.frame k (keeps k h h')))
      ((tail.frame 34 (by decide)).trans (by simp [d,next,opsRun,Op.apply,h34,listData,Data.list,Data.right]))
      ((tail.frame 35 (by decide)).trans (by simp [d,next,opsRun,Op.apply,h35,listData,Data.list,Data.right]))
      ((tail.frame 36 (by decide)).trans (by simp [d,next,opsRun,Op.apply,h36,listData,Data.list,Data.right]))
      (by have g37 := (hg.frame 37 (by decide)).trans ((hd.frame 37 (by decide)).trans h37)
          have g33 : g 33 = bit := (congrFun rr 33).trans u33
          simp [b,Op.apply,g37,g33,Data.list])
    exact ⟨out,_,Exec.loop_pair h34 he ho,by rw [List.length_cons,Nat.succ_mul js.length]; omega,by simpa [bit] using hout⟩

def prep : List (Op 40) := [.left 6 39,.right 27 39]
def start : List (Op 40) := [.copy 28 1,.copy 34 24,.copy 35 25,.copy 36 26,.clear 37,.clear 38]
def setup : Code 40 := .seq (opsCode prep) (.seq (LabelBitmapMachine.code.rename (low (by decide))) (opsCode start))
def reverseRegs : Fin 5 → Fin 40 := ![0,38,1,37,2]
theorem reverse_inj : Function.Injective reverseRegs := by decide
def code : Code 40 := .seq setup (.seq loop (restoreLoop.rename reverseRegs))
def budget (n m count : ℕ) := count*(14*B n m+16)+m*(RemainderCellMachine.budget n m count+23)+34

structure Inputs (a : Incidences.Array G) (R : Finset ℕ) (rev : Bool) (q : ℕ) (r : Report) (s : Store 40) : Prop where
  rows : s 24 = SplitMachine.table a rev
  cols : s 25 = SplitMachine.table a (!rev)
  mask : s 26 = liveMask a R
  quotaVal : s 29 = Data.unary q
  report : s 39 = ReplayReportMachine.reportData r.selected r.labels

set_option maxRecDepth 30000 in
theorem code_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (q : ℕ) (r : Report)
    (bounds : RemainderCellMachine.labelBounds (B n a.edges.length) a.edges.length r) (bS : ∀ y∈r.selected,y≤B n a.edges.length)
    (count : ℕ) (hS : r.selected.card≤count) (hL : r.labels.length≤count) (s : Store 40) (hin : Inputs a R rev q r s) :
    ∃ out c, Exec code s out c ∧ c≤budget n a.edges.length count ∧ out 38 = liveMask a (a.remainder R rev q r) := by
  let d := opsRun prep s
  have hd : Exec (opsCode prep) s d 5 := opsCode_exec ..
  obtain ⟨v,c,bs,hv,hc,v1,hlen,rep⟩ := LabelBitmapMachine.code_exec (sortRows r.selected) _ (fun y hy => bS _ ((mem_sort _).mp hy)) (d ∘ low (by decide))
    (by simp [d,prep,opsRun,Op.apply,Function.comp_apply,low,hin.report,ReplayReportMachine.reportData,ReplayStepMachine.rowData,Data.left])
  obtain ⟨g,hg,rp⟩ := hv.rename _ (low_inj _) d rfl
  let b := opsRun start g
  have hb : Exec (opsCode start) g b 13 := opsCode_exec ..
  have he : Exec setup s b _ := Exec.seq hd (Exec.seq hg hb)
  have hh : RemainderCellMachine.Inputs a R rev q r (b ∘ low (by decide)) := by
    refine ⟨(he.frame 24 (by decide)).trans hin.rows,(he.frame 25 (by decide)).trans hin.cols,(he.frame 26 (by decide)).trans hin.mask,
      ?_,⟨bs,?_,hlen,by simpa [sortRows] using rep⟩,(he.frame 29 (by decide)).trans hin.quotaVal⟩
    · change b 27 = Data.list (r.labels.map ReplayStepMachine.rowData)
      rw [hb.frame 27 (by decide),hg.frame 27 (by decide)]
      simp [d,prep,opsRun,Op.apply,hin.report,ReplayReportMachine.reportData,Data.right]
    · simpa [b,start,opsRun,Op.apply,Function.comp_apply,low] using (congrFun rp 1).trans v1
  let hpre := Exec.seq hd hg
  let xs := List.range a.edges.length
  let f := fun j => Data.bit (decide (j∈a.remainder R rev q r))
  obtain ⟨z,k,hz,hk,z37⟩ := loop_exec a R hr rev q r bounds xs (by intro j hj; simpa [xs,Array.allSlots] using List.mem_toFinset.mp hj) [] b hh
    (by simpa [b,start,opsRun,Op.apply] using (hpre.frame 24 (by decide)).trans hin.rows)
    (by simpa [b,start,opsRun,Op.apply] using (hpre.frame 25 (by decide)).trans hin.cols)
    (by simpa [b,start,opsRun,Op.apply] using (hpre.frame 26 (by decide)).trans hin.mask) rfl
  obtain ⟨u,hu,_,u1,_,_⟩ := restoreLoop_exec (xs.map f).reverse [] (z ∘ reverseRegs)
    (by simpa [reverseRegs,xs,f] using z37) (by simpa [reverseRegs,b,start,opsRun,Op.apply,Data.list] using hz.frame 38 (by decide))
  obtain ⟨out,ho,rp⟩ := hu.rename _ reverse_inj z rfl
  have hmono : RemainderCellMachine.budget n a.edges.length r.labels.length ≤ RemainderCellMachine.budget n a.edges.length count := by
    unfold RemainderCellMachine.budget RemainderCellMachine.quotaCost QuotaGroupsMachine.budget; gcongr
  have hm := Nat.mul_le_mul_left a.edges.length (Nat.add_le_add_right hmono 17)
  have hs' := Nat.mul_le_mul_right (14*B n a.edges.length+16) hS
  simp only [sortRows,length_sort] at hc
  change c ≤ r.selected.card*(14*B n a.edges.length+16)+9 at hc
  refine ⟨out,_,Exec.seq he (Exec.seq hz ho),?_,by simpa [liveMask,listData,xs,f] using (congrFun rp 1).trans u1⟩
  simp only [xs,List.length_range,List.length_reverse,List.length_map] at hk ⊢
  unfold budget; rw [show RemainderCellMachine.budget n a.edges.length count+23 = (RemainderCellMachine.budget n a.edges.length count+17)+6 by omega,
    Nat.mul_add a.edges.length]; omega

end OptimalSorting.RemainderMachine
