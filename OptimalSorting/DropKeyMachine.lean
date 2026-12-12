import OptimalSorting.ColumnTable

namespace OptimalSorting.DropKeyMachine
open Model Incidences Finset GeneralizedSorting.Machine CellScanMachine PhysicalCellMachine
variable {n : ℕ} {G : Graph n}

def push : Code 14 := .branch 2 (opsCode [.left 2 8,.pair 12 2 12]) (.op (.pair 12 13 12))
def body : Code 14 := .seq (equal 6 10) (.seq push (opsCode [.right 6 6,.right 8 8]))
def loop : Code 14 := .loop 6 body

def remaining {α : Type} (key : α → ℕ) (live : α → Bool) (y : ℕ) (j : α) :=
  Data.bit (live j && decide (key j ≠ y))

theorem loop_exec {α : Type} (key : α → ℕ) (live : α → Bool) (y B : ℕ) (xs : List α)
    (bound : ∀ j ∈ xs, key j ≤ B) (acc : List Data) (s : Store 14)
    (h6 : s 6 = listData (fun j => Data.unary (key j)) xs) (h8 : s 8 = listData (fun j => Data.bit (live j)) xs)
    (h10 : s 10 = Data.unary y) (h12 : s 12 = Data.list acc) (h13 : s 13 = .nil) :
    ∃ t c, Exec loop s t c ∧ c ≤ xs.length*(7*B+30)+1 ∧
      t 12 = Data.list ((xs.map (remaining key live y)).reverse ++ acc) := by
  induction xs generalizing s acc with
  | nil => exact ⟨s,1,Exec.loop_nil h6,by simp,by simpa using h12⟩
  | cons j js ih =>
    obtain ⟨a,c,ha,hc,ha2⟩ := equal_exec 6 10 (by decide) (key j) y _ s h6 h10
    have ha8 := (ha.frame 8 (by decide)).trans h8
    have ha12 := (ha.frame 12 (by decide)).trans h12
    have ha13 := (ha.frame 13 (by decide)).trans h13
    obtain ⟨b,d,hb,hd,hb12⟩ : ∃ b d, Exec push a b d ∧ d ≤ 6 ∧
        b 12 = Data.list (remaining key live y j :: acc) := by
      by_cases hy : key j = y
      · exact ⟨_,_,Exec.branch_pair (by simpa [hy,Data.bit] using ha2) (Exec.op _ a),by decide,
          by simp [Op.apply,ha12,ha13,remaining,hy,Data.list,Data.bit]⟩
      · let ops : List (Op 14) := [.left 2 8,.pair 12 2 12]
        have he : Exec (opsCode ops) a (opsRun ops a) 5 := opsCode_exec ..
        exact ⟨_,_,Exec.branch_nil (by simpa [hy,Data.bit] using ha2) he,by decide,
          by simp [ops,opsRun,Op.apply,remaining,hy,ha8,ha12,listData,Data.list,Data.left]⟩
    let ops : List (Op 14) := [.right 6 6,.right 8 8]
    let g := opsRun ops b
    have hg : Exec (opsCode ops) b g 5 := opsCode_exec ..
    have he : Exec body s g (1+c+(1+d+5)) := Exec.seq ha (Exec.seq hb hg)
    have hb6 := (hb.frame 6 (by decide)).trans ((ha.frame 6 (by decide)).trans h6)
    have hb8 := (hb.frame 8 (by decide)).trans ha8
    obtain ⟨out,e,ho,hle,ho12⟩ := ih (fun j hj => bound j (.tail _ hj)) _ g
      (by simp [g,ops,opsRun,Op.apply,hb6,listData,Data.list,Data.right])
      (by simp [g,ops,opsRun,Op.apply,hb8,listData,Data.list,Data.right])
      ((he.frame 10 (by decide)).trans h10) ((hg.frame 12 (by decide)).trans hb12)
      ((he.frame 13 (by decide)).trans h13)
    refine ⟨out,_,Exec.loop_pair h6 he ho,?_,by simpa using ho12⟩
    have := bound j (by simp)
    rw [List.length_cons,Nat.succ_mul]; omega

def code : Code 14 := .seq (opsCode [.clear 12,.clear 13]) (.seq loop (restoreLoop.rename ColumnTableMachine.reverseRegs))

def budget (n m : ℕ) := m*(7*(n+m+1)^2+36)+9

theorem code_exec (a : Incidences.Array G) (R : Finset ℕ) (side : Bool) (y : ℕ) (s : Store 14)
    (h6 : s 6 = SplitMachine.table a side) (h8 : s 8 = liveMask a R) (h10 : s 10 = Data.unary y) :
    ∃ out c, Exec code s out c ∧ c ≤ budget n a.edges.length ∧
      out 13 = liveMask a (R.filter fun j => a.code side j ≠ y) := by
  let ops : List (Op 14) := [.clear 12,.clear 13]
  let b := opsRun ops s
  have hb : Exec (opsCode ops) s b 5 := opsCode_exec ..
  let xs := List.range a.edges.length
  let data := xs.map (remaining (a.code side) (fun j => decide (j∈R)) y)
  obtain ⟨d,c,hd,hc,hd12⟩ := loop_exec (a.code side) (fun j => decide (j∈R)) y ((n+a.edges.length+1)^2) xs
    (fun j hj => SplitMachine.identifier_bound a side (List.mem_range.mp hj)) [] b
    ((hb.frame 6 (by decide)).trans h6) ((hb.frame 8 (by decide)).trans h8) ((hb.frame 10 (by decide)).trans h10) rfl rfl
  obtain ⟨u,hu,_,hu1,_,_⟩ := restoreLoop_exec data.reverse [] (d ∘ ColumnTableMachine.reverseRegs)
    (by simpa [data,ColumnTableMachine.reverseRegs] using hd12)
    (by simpa [ColumnTableMachine.reverseRegs,b,ops,opsRun,Op.apply,Data.list] using hd.frame 13 (by decide))
  obtain ⟨out,ho,hr⟩ := hu.rename _ ColumnTableMachine.reverse_inj d rfl
  refine ⟨out,_,Exec.seq hb (Exec.seq hd ho),?_,?_⟩
  · simp only [List.length_reverse,data,List.length_map,xs,List.length_range] at hc ⊢
    unfold budget; rw [show 7*(n+a.edges.length+1)^2+36 = (7*(n+a.edges.length+1)^2+30)+6 by omega,Nat.mul_add]
    omega
  · have hout : out 13 = Data.list data := by simpa using (congrFun hr 1).trans hu1
    rw [hout]
    unfold data liveMask listData
    congr 2
    funext j
    simp [remaining]

end OptimalSorting.DropKeyMachine
