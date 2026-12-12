import OptimalSorting.SparseMark

namespace OptimalSorting.BitmapLabels
open Finset GeneralizedSorting.Machine SparseMark

/-- Ascending indices of the true cells, starting at the first cell's label. -/
def labels : List Bool → ℕ → List ℕ
  | [],_ => []
  | b::bs,start => if b then start :: labels bs (start+1) else labels bs (start+1)

theorem mem_labels (bs : List Bool) (start y : ℕ) :
    y ∈ labels bs start ↔ ∃ j, y = start+j ∧ atIndex bs j = true := by
  induction bs generalizing start y with
  | nil => simp [labels,atIndex]
  | cons b bs ih =>
    cases b <;> simp only [labels,Bool.false_eq_true,if_false,if_true,List.mem_cons,ih]
    · constructor
      · rintro ⟨j,rfl,hj⟩; exact ⟨j+1,by omega,hj⟩
      · rintro ⟨j,rfl,hj⟩; cases j with
        | zero => contradiction
        | succ j => exact ⟨j,by omega,hj⟩
    · constructor
      · rintro (rfl | ⟨j,rfl,hj⟩)
        · exact ⟨0,rfl,rfl⟩
        · exact ⟨j+1,by omega,hj⟩
      · rintro ⟨j,rfl,hj⟩; cases j with
        | zero => exact Or.inl rfl
        | succ j => exact Or.inr ⟨j,by omega,hj⟩

theorem strict (bs : List Bool) (start : ℕ) : (labels bs start).Pairwise (· < ·) := by
  induction bs generalizing start with
  | nil => exact .nil
  | cons b bs ih =>
    cases b with
    | false => exact ih _
    | true =>
      refine List.Pairwise.cons (fun y hy => ?_) (ih _)
      obtain ⟨j,hy,_⟩ := (mem_labels bs (start+1) y).mp hy
      omega

theorem length_le (bs : List Bool) (start : ℕ) : (labels bs start).length ≤ bs.length := by
  induction bs generalizing start with
  | nil => exact le_rfl
  | cons b bs ih => cases b <;> simp [labels] <;> have := ih (start+1) <;> omega

theorem sorted_set (bs : List Bool) (S : Finset ℕ) (h : ∀ y, atIndex bs y = true ↔ y ∈ S) :
    labels bs 0 = S.sort (· ≤ ·) := by
  have hs : (labels bs 0).toFinset = S := by ext y; simpa [mem_labels] using h y
  have hd : (labels bs 0).Nodup := (strict bs 0).imp fun h => Nat.ne_of_lt h
  exact ((List.toFinset_sort (· ≤ ·) hd).mpr ((strict bs 0).imp Nat.le_of_lt)).symm.trans (congrArg _ hs)

def low : Fin 5 → Fin 10 := ![0,9,1,8,2]
theorem low_inj : Function.Injective low := by decide

def next : List (Op 10) := [.left 2 5,.right 5 5]
def body : Code 10 := .seq (opsCode next) (.seq (.branch 2 .skip (.op (.pair 8 6 8))) (.op (.pair 6 7 6)))
def loop : Code 10 := .loop 5 body

theorem loop_exec (bs : List Bool) (start : ℕ) (acc : List Data) (s : Store 10)
    (h5 : s 5 = bitmap bs) (h6 : s 6 = Data.unary start) (h7 : s 7 = .nil) (h8 : s 8 = Data.list acc) :
    ∃ out, Exec loop s out (11*bs.length+1) ∧ out 8 = Data.list (((labels bs start).map Data.unary).reverse ++ acc) := by
  induction bs generalizing start acc s with
  | nil => exact ⟨s,Exec.loop_nil h5,by simpa [labels] using h8⟩
  | cons b bs ih =>
    let a := opsRun next s
    have ha : Exec (opsCode next) s a 5 := opsCode_exec ..
    have ha2 : a 2 = Data.bit b := by simp [a,next,opsRun,Op.apply,h5,bitmap,Data.list,Data.left]
    have ha5 : a 5 = bitmap bs := by simp [a,next,opsRun,Op.apply,h5,bitmap,Data.list,Data.right]
    have ha6 := (ha.frame 6 (by decide)).trans h6
    have ha8 := (ha.frame 8 (by decide)).trans h8
    let acc' := if b then Data.unary start :: acc else acc
    obtain ⟨d,hd,hd8⟩ : ∃ d, Exec (.branch 2 .skip (.op (.pair 8 6 8))) a d 2 ∧ d 8 = Data.list acc' := by
      cases b with
      | false => exact ⟨_,Exec.branch_nil ha2 (Exec.skip a),ha8⟩
      | true => exact ⟨_,Exec.branch_pair ha2 (Exec.op _ a),by simp [Op.apply,acc',ha6,ha8,Data.list]⟩
    let f := (Op.pair (6 : Fin 10) 7 6).apply d
    have hf : Exec (.op (.pair 6 7 6)) d f 1 := Exec.op _ _
    have he : Exec body s f 10 := Exec.seq ha (Exec.seq hd hf)
    have hd6 := (hd.frame 6 (by decide)).trans ha6
    have hd7 := (hd.frame 7 (by decide)).trans ((ha.frame 7 (by decide)).trans h7)
    obtain ⟨out,ho,hout⟩ := ih (start+1) acc' f ((hf.frame 5 (by decide)).trans ((hd.frame 5 (by decide)).trans ha5))
      (by simp [f,Op.apply,hd7,hd6,Data.unary]) ((he.frame 7 (by decide)).trans h7) ((hf.frame 8 (by decide)).trans hd8)
    refine ⟨out,?_,?_⟩
    · have hh := Exec.loop_pair h5 he ho
      convert hh using 1; simp; omega
    · cases b <;> simpa [labels,acc'] using hout

def code : Code 10 := .seq (opsCode [.clear 6,.clear 7,.clear 8,.clear 9]) (.seq loop (restoreLoop.rename low))

theorem code_exec (bs : List Bool) (s : Store 10) (h5 : s 5 = bitmap bs) :
    ∃ out c, Exec code s out c ∧ c ≤ 17*bs.length+13 ∧ out 9 = Data.list ((labels bs 0).map Data.unary) := by
  let ops : List (Op 10) := [.clear 6,.clear 7,.clear 8,.clear 9]
  let a := opsRun ops s
  have ha : Exec (opsCode ops) s a 9 := opsCode_exec ..
  obtain ⟨d,hd,hd8⟩ := loop_exec bs 0 [] a ((ha.frame 5 (by decide)).trans h5) rfl rfl rfl
  obtain ⟨u,hu,_,hu1,_,_⟩ := restoreLoop_exec ((labels bs 0).map Data.unary).reverse [] (d ∘ low)
    (by simpa [low] using hd8) (by simpa [low,a,ops,opsRun,Op.apply,Data.list] using hd.frame 9 (by decide))
  obtain ⟨out,ho,hr⟩ := hu.rename _ low_inj d rfl
  refine ⟨out,_,Exec.seq ha (Exec.seq hd ho),?_,by simpa using (congrFun hr 1).trans hu1⟩
  simp only [List.length_map,List.length_reverse]; have := length_le bs 0; omega

end OptimalSorting.BitmapLabels
