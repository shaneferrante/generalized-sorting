import OptimalSorting.BitmapLabels
import OptimalSorting.OrdinaryScreen
import OptimalSorting.PhysicalCellMachine

namespace OptimalSorting.ActiveColumnsMachine
open Model Incidences Finset GeneralizedSorting.Machine CellScanMachine SparseMark
variable {n : ℕ} {G : Graph n}

def populate {α : Type} (key : α → ℕ) (live : α → Bool) : List α → List Bool → List Bool
  | [],bs => bs
  | j::js,bs => populate key live js (if live j then set (key j) bs else bs)

theorem cell_spec {α : Type} (key : α → ℕ) (live : α → Bool) (xs : List α) (bs : List Bool) (y : ℕ) :
    atIndex (populate key live xs bs) y = true ↔
      atIndex bs y = true ∨ ∃ j∈xs, live j = true ∧ key j = y := by
  induction xs generalizing bs with
  | nil => simp [populate]
  | cons j js ih =>
    cases h : live j <;> simp [populate,h,ih,set_spec,eq_comm (a := y)]; tauto

theorem size_bound {α : Type} (key : α → ℕ) (live : α → Bool) (xs : List α) (bs : List Bool) (B : ℕ)
    (h : ∀ j ∈ xs, key j ≤ B) (hb : bs.length ≤ B+1) : (populate key live xs bs).length ≤ B+1 := by
  induction xs generalizing bs with
  | nil => exact hb
  | cons j js ih =>
    apply ih _ (fun j hj => h j (.tail _ hj))
    cases hj : live j <;> simp [set_length,hb,h j (by simp)]

def low : Fin 5 → Fin 10 := Fin.castLE (by decide)
theorem low_inj : Function.Injective low := by decide
def next : List (Op 10) := [.left 8 7,.right 7 7,.left 0 6,.right 6 6]
def markIf : Code 10 := .branch 8 .skip (writeCode.rename low)
def body : Code 10 := .seq (opsCode next) markIf
def loop : Code 10 := .loop 6 body

theorem loop_exec {α : Type} (key : α → ℕ) (live : α → Bool) (B : ℕ) (xs : List α)
    (bound : ∀ j∈xs, key j ≤ B) (bs : List Bool) (s : Store 10)
    (h6 : s 6 = listData (fun j => Data.unary (key j)) xs) (h7 : s 7 = listData (fun j => Data.bit (live j)) xs)
    (h1 : s 1 = bitmap bs) (h2 : s 2 = Data.bit true) :
    ∃ out c, Exec loop s out c ∧ c ≤ xs.length*(14*B+21)+1 ∧ out 1 = bitmap (populate key live xs bs) := by
  induction xs generalizing bs s with
  | nil => exact ⟨s,1,Exec.loop_nil h6,by simp,h1⟩
  | cons j js ih =>
    let a := opsRun next s
    have ha : Exec (opsCode next) s a 9 := opsCode_exec ..
    have ha8 : a 8 = Data.bit (live j) := by simp [a,next,opsRun,Op.apply,h7,listData,Data.list,Data.left]
    have ha0 : a 0 = Data.unary (key j) := by simp [a,next,opsRun,Op.apply,h6,listData,Data.list,Data.left]
    have ha1 := (ha.frame 1 (by decide)).trans h1
    have ha2 := (ha.frame 2 (by decide)).trans h2
    let bs' := if live j then set (key j) bs else bs
    obtain ⟨b,c,hb,hc,hb1⟩ : ∃ b c, Exec markIf a b c ∧ c ≤ 14*(key j)+10 ∧ b 1 = bitmap bs' := by
      cases hv : live j with
      | false => exact ⟨a,_,Exec.branch_nil (by simpa [hv,Data.bit] using ha8) (Exec.skip a),by omega,by simpa [bs',hv] using ha1⟩
      | true =>
        obtain ⟨u,hu,hu1⟩ := write_exec (key j) bs (a ∘ low) ha0 ha1 ha2
        obtain ⟨b,hb,hr⟩ := hu.rename _ low_inj a rfl
        exact ⟨b,_,Exec.branch_pair (by simpa [hv,Data.bit] using ha8) hb,by omega,by simpa [bs',hv] using (congrFun hr 1).trans hu1⟩
    have he : Exec body s b (1+9+c) := Exec.seq ha hb
    obtain ⟨out,k,ho,hk,hout⟩ := ih (fun j hj => bound j (.tail _ hj)) bs' b
      ((hb.frame 6 (by decide)).trans (by simp [a,next,opsRun,Op.apply,h6,listData,Data.list,Data.right]))
      ((hb.frame 7 (by decide)).trans (by simp [a,next,opsRun,Op.apply,h7,listData,Data.list,Data.right]))
      hb1 ((he.frame 2 (by decide)).trans h2)
    exact ⟨out,_,Exec.loop_pair h6 he ho,by rw [List.length_cons,Nat.succ_mul]; have := bound j (by simp); omega,hout⟩

def code : Code 10 := .seq (opsCode [.clear 1,.clear 2,.pair 2 2 2])
  (.seq loop (.seq (.op (.copy 5 1)) BitmapLabels.code))
def budget (n m : ℕ) := let B := (n+m+1)^2; m*(14*B+21)+17*(B+1)+25

theorem code_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool) (s : Store 10)
    (h6 : s 6 = SplitMachine.table a (!rev)) (h7 : s 7 = PhysicalCellMachine.liveMask a R) :
    ∃ out c, Exec code s out c ∧ c ≤ budget n a.edges.length ∧
      out 9 = Data.list ((SearchProgram.Layout.sortRows (a.columns R rev)).map Data.unary) := by
  let ops : List (Op 10) := [.clear 1,.clear 2,.pair 2 2 2]
  let d := opsRun ops s
  have hd : Exec (opsCode ops) s d 7 := opsCode_exec ..
  let B := (n+a.edges.length+1)^2
  let xs := List.range a.edges.length
  let key := a.code (!rev)
  let live := fun j => decide (j∈R)
  have bound (j : ℕ) (hj : j∈xs) : key j ≤ B := SplitMachine.identifier_bound a _ (List.mem_range.mp hj)
  let bs := populate key live xs []
  obtain ⟨f,c,hf,hc,hf1⟩ := loop_exec key live B xs bound [] d
    ((hd.frame 6 (by decide)).trans h6) ((hd.frame 7 (by decide)).trans h7) rfl rfl
  let g := (Op.copy (5 : Fin 10) 1).apply f
  have hg : Exec (.op (.copy 5 1)) f g 1 := Exec.op _ _
  obtain ⟨out,l,ho,hl,ho9⟩ := BitmapLabels.code_exec bs g (by simpa [g,Op.apply] using hf1)
  have hs : ∀ y, atIndex bs y = true ↔ y ∈ a.columns R rev := by
    intro y
    rw [show bs = populate key live xs [] from rfl,cell_spec]
    simp only [atIndex,List.getElem?_nil,Option.getD_none,Bool.false_eq_true,false_or,live,decide_eq_true_eq,
      Array.columns,mem_image]
    exact ⟨fun ⟨j,_,hR,hy⟩ => ⟨j,hR,hy⟩,fun ⟨j,hR,hy⟩ => ⟨j,List.mem_range.mpr (mem_range.mp (hr hR)),hR,hy⟩⟩
  rw [BitmapLabels.sorted_set bs _ hs] at ho9
  refine ⟨out,_,Exec.seq hd (Exec.seq hf (Exec.seq hg ho)),?_,ho9⟩
  have hh : bs.length ≤ B+1 := size_bound key live xs [] B bound (by simp)
  simp only [xs,List.length_range] at hc
  change _ ≤ a.edges.length*(14*B+21)+17*(B+1)+25
  omega

end OptimalSorting.ActiveColumnsMachine
