import OptimalSorting.PositionMachine
import GeneralizedSorting.MachineDivision
import GeneralizedSorting.MachineArithmetic
import GeneralizedSorting.MachineCompare
import GeneralizedSorting.RamCompiledRun

namespace OptimalSorting.PositionMachine
open GeneralizedSorting GeneralizedSorting.Machine Finset DegreeSplit

def pairBranch (small : Bool) : Code 12 :=
  let ops := if small then [.copy 0 9,.copy 1 9,.copy 2 10]
    else [.copy 0 10,.clear 3,.pair 1 3 10,.copy 2 9]
  .seq (opsCode ops) (multiplyAddCode.rename (regs (by decide)))

def pairCode : Code 12 := .seq (opsCode [.copy 0 10,.copy 1 9]) (.seq (compareCode.rename (regs (by decide)))
  (.branch 2 (pairBranch false) (pairBranch true)))

theorem pair_branch (x y : ℕ) (s : Store 12) (h10 : s 10 = Data.unary x) (h9 : s 9 = Data.unary y)
    (B : ℕ) (hx : x ≤ B) (hy : y ≤ B) :
    ∃ out c, Exec (pairBranch (decide (x<y))) s out c ∧ c ≤ (B+1)*(4*B+8)+13 ∧
      out 2 = Data.unary (Nat.pair x y) := by
  by_cases h : x<y
  · let ops : List (Op 12) := [.copy 0 9,.copy 1 9,.copy 2 10]
    let t := opsRun ops s
    have hs : Exec (opsCode ops) s t 7 := opsCode_exec ..
    obtain ⟨a,hh,ha,_,_⟩ := multiplyAddCode_exec y y x (t ∘ regs (by decide))
      (by simp [t,ops,opsRun,Op.apply,h9,regs,Function.comp_apply])
      (by simp [t,ops,opsRun,Op.apply,h9,regs,Function.comp_apply])
      (by simp [t,ops,opsRun,Op.apply,h10,regs,Function.comp_apply])
    obtain ⟨out,he,ho⟩ := hh.rename _ (regs_inj _) t rfl
    simp only [h,decide_true]
    refine ⟨out,_,Exec.seq hs he,?_,(congrFun ho 2).trans (by simpa [Nat.pair,h] using ha)⟩
    have hb : y*(4*y+8) ≤ (B+1)*(4*B+8) := Nat.mul_le_mul (by omega) (by omega)
    omega
  · let ops : List (Op 12) := [.copy 0 10,.clear 3,.pair 1 3 10,.copy 2 9]
    let t := opsRun ops s
    have hs : Exec (opsCode ops) s t 9 := opsCode_exec ..
    obtain ⟨a,hh,ha,_,_⟩ := multiplyAddCode_exec x (x+1) y (t ∘ regs (by decide))
      (by simp [t,ops,opsRun,Op.apply,h10,regs,Function.comp_apply])
      (by simp [t,ops,opsRun,Op.apply,h10,regs,Function.comp_apply,Data.unary])
      (by simp [t,ops,opsRun,Op.apply,h9,regs,Function.comp_apply])
    obtain ⟨out,he,ho⟩ := hh.rename _ (regs_inj _) t rfl
    simp only [h,decide_false]
    refine ⟨out,_,Exec.seq hs he,?_,(congrFun ho 2).trans (by simpa [Nat.pair,h,Nat.mul_add] using ha)⟩
    have hb : (x+1)*(4*x+8) ≤ (B+1)*(4*B+8) := Nat.mul_le_mul (by omega) (by omega)
    omega

theorem pair_code (x y B : ℕ) (hx : x ≤ B) (hy : y ≤ B) (s : Store 12)
    (h10 : s 10 = Data.unary x) (h9 : s 9 = Data.unary y) :
    ∃ out c, Exec pairCode s out c ∧ c ≤ (B+1)*(4*B+8)+5*B+27 ∧ out 2 = Data.unary (Nat.pair x y) := by
  let ops : List (Op 12) := [.copy 0 10,.copy 1 9]
  let t := opsRun ops s
  have hs : Exec (opsCode ops) s t 5 := opsCode_exec ..
  obtain ⟨a,cc,hh,hcc,ha,_⟩ := compareCode_exec x y (t ∘ regs (by decide))
    (by simp [t,ops,opsRun,Op.apply,h10,regs,Function.comp_apply])
    (by simp [t,ops,opsRun,Op.apply,h9,regs,Function.comp_apply])
  obtain ⟨b,hb,hv⟩ := hh.rename _ (regs_inj _) t rfl
  have hb2 : b 2 = Data.bit (decide (x<y)) := (congrFun hv 2).trans ha
  obtain ⟨out,c,he,hc,ho⟩ := pair_branch x y b ((hb.frame 10 (by decide)).trans ((hs.frame 10 (by decide)).trans h10))
    ((hb.frame 9 (by decide)).trans ((hs.frame 9 (by decide)).trans h9)) B hx hy
  have hbranch : Exec (.branch 2 (pairBranch false) (pairBranch true)) b out (1+c) := by
    by_cases h : x<y
    · exact Exec.branch_pair (by simpa [h,Data.bit] using hb2) (by simpa [h] using he)
    · exact Exec.branch_nil (by simpa [h,Data.bit] using hb2) (by simpa [h] using he)
  exact ⟨out,_,Exec.seq hs (Exec.seq hb hbranch),by omega,ho⟩

def copyCode : Code 12 := .seq positionCode (.seq (opsCode [.copy 0 5,.copy 1 11])
  (.seq (divisionCode.rename (regs (by decide))) (.seq (.op (.copy 9 4)) pairCode)))

def copyBudget (N m : ℕ) := m*(7*N+28)+13*m+(N+m+1)*(4*(N+m)+8)+5*(N+m)+74

/-- The program reads the public list of endpoint labels and returns exactly
the copy identifier used by the degree split. -/
theorem copy_code (v : ℕ → ℕ) (m i N D : ℕ) (hi : i<m) (hv : ∀ j<m, v j ≤ N) (s : Store 12)
    (h8 : s 8 = Data.list (((List.range m).map v).map Data.unary)) (h9 : s 9 = Data.unary i)
    (h11 : s 11 = Data.unary D) :
    ∃ out c, Exec copyCode s out c ∧ c ≤ copyBudget N m ∧ out 2 = Data.unary (copy (range m) v D i) := by
  let xs := (List.range m).map v
  have hx : i<xs.length := by simpa [xs] using hi
  have hxs (x : ℕ) (hh : x∈xs) : x ≤ N := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hh; exact hv j (List.mem_range.mp hj)
  obtain ⟨a,ca,ha,hca,ha10,ha5⟩ := position_code xs i N hx hxs s h8 h9
  have hv10 : a 10 = Data.unary (v i) := by simpa [xs] using ha10
  let p := position (range m) v i
  have hp : p ≤ m := by
    have hh := (pos_lt v (mem_range.mpr hi)).le.trans (card_le_card (filter_subset (fun j => v j=v i) (range m)))
    simpa only [card_range] using hh
  have h5 : a 5 = Data.unary p := by rw [show p = (xs.take i).count (v i) from position_list v hi]; simpa [xs] using ha5
  let ops : List (Op 12) := [.copy 0 5,.copy 1 11]
  let b := opsRun ops a
  have hb : Exec (opsCode ops) a b 5 := opsCode_exec ..
  have ha11 := (ha.frame 11 (by decide)).trans h11
  obtain ⟨sm,cd,hd,hcd,ho4,_,_⟩ := divisionCode_exec p D (b ∘ regs (by decide))
    (by simp [b,ops,opsRun,Op.apply,regs,Function.comp_apply,h5])
    (by simp [b,ops,opsRun,Op.apply,regs,Function.comp_apply,ha11])
  obtain ⟨d,hex,hval⟩ := hd.rename _ (regs_inj _) b rfl
  let t := (Op.copy (9 : Fin 12) 4).apply d
  have ht : Exec (.op (.copy 9 4)) d t 1 := Exec.op _ d
  have ht9 : t 9 = Data.unary (p/D) := (show t 9 = d 4 by simp [t,Op.apply]).trans ((congrFun hval 4).trans ho4)
  have ht10 := (ht.frame 10 (by decide)).trans ((hex.frame 10 (by decide)).trans ((hb.frame 10 (by decide)).trans hv10))
  obtain ⟨out,cc,he,hcc,ho⟩ := pair_code (v i) (p/D) (N+m) ((hv i hi).trans (Nat.le_add_right ..))
    ((Nat.div_le_self ..).trans (hp.trans (Nat.le_add_left ..))) t ht10 ht9
  refine ⟨out,_,Exec.seq ha (Exec.seq hb (Exec.seq hex (Exec.seq ht he))),?_,ho⟩
  have hi' := Nat.mul_le_mul_right (7*N+28) hi.le
  unfold copyBudget; omega

end OptimalSorting.PositionMachine
