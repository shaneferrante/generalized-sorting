import OptimalSorting.QuotaGroupsMachine

namespace OptimalSorting.QuotaTakeMachine
open Finset GeneralizedSorting.Machine CellScanMachine SearchProgram.Layout

def compare : Code 14 := .seq (equal 7 8) (.branch 2 .skip (.op (.copy 9 2)))
def test : Code 14 := .branch 10 .skip compare
def advance : List (Op 14) := [.right 7 7,.right 10 10]
def rowBody : Code 14 := .seq test (opsCode advance)
def rowLoop : Code 14 := .loop 7 rowBody
def groupBody : Code 14 := .seq (opsCode [.left 7 11,.right 11 11]) rowLoop
def groupLoop : Code 14 := .loop 11 groupBody
def code : Code 14 := .seq (.op (.clear 9)) groupLoop

theorem test_exec (x y k : ℕ) (found : Bool) (tail : Data) (s : Store 14) (h7 : s 7 = .pair (Data.unary x) tail)
    (h8 : s 8 = Data.unary y) (h9 : s 9 = Data.bit found) (h10 : s 10 = Data.unary k) :
    ∃ out c, Exec test s out c ∧ c≤7*x+20 ∧ out 9 = Data.bit (found || decide (0<k ∧ y=x)) := by
  cases k with
  | zero => exact ⟨s,_,Exec.branch_nil h10 (Exec.skip s),by omega,by simpa using h9⟩
  | succ k =>
    obtain ⟨d,c,hd,hc,d2⟩ := equal_exec 7 8 (by decide) x y tail s h7 h8
    by_cases he : x=y
    · exact ⟨_,_,Exec.branch_pair h10 (Exec.seq hd (Exec.branch_pair (by simpa [he,Data.bit] using d2) (Exec.op (.copy 9 2) d))),
        by omega,by simp [Op.apply,d2,he]⟩
    · exact ⟨d,_,Exec.branch_pair h10 (Exec.seq hd (Exec.branch_nil (by simpa [he,Data.bit] using d2) (Exec.skip d))),
        by omega,by simpa [Ne.symm he] using (hd.frame 9 (by decide)).trans h9⟩

theorem rows_exec (rows : List ℕ) (limit : ℕ) (bound : ∀ x∈rows, x≤limit) (k y : ℕ) (found : Bool) (s : Store 14)
    (h7 : s 7 = QuotaGroupsMachine.data rows) (h8 : s 8 = Data.unary y) (h9 : s 9 = Data.bit found) (h10 : s 10 = Data.unary k) :
    ∃ out c, Exec rowLoop s out c ∧ c ≤ rows.length*(7*limit+27)+1 ∧ out 10 = Data.unary (k-rows.length) ∧
      out 9 = Data.bit (found || decide (y∈rows.take k)) := by
  induction rows generalizing s k found with
  | nil => exact ⟨s,_,Exec.loop_nil h7,by simp,by simpa using h10,by simpa using h9⟩
  | cons x xs ih =>
    obtain ⟨d,c,hd,hc,d9⟩ := test_exec x y k found _ s h7 h8 h9 h10
    let g := opsRun advance d
    have hg : Exec (opsCode advance) d g 5 := opsCode_exec ..
    have d7 := (hd.frame 7 (by decide)).trans h7
    have d10 := (hd.frame 10 (by decide)).trans h10
    have g10 : g 10 = Data.unary (k-1) := by cases k <;> simp [g,advance,opsRun,Op.apply,d10,Data.unary,Data.right]
    have he : Exec rowBody s g _ := Exec.seq hd hg
    obtain ⟨out,v,ho,hv,hout,hout'⟩ := ih (fun u hu => bound _ (.tail _ hu)) (k-1) (found || decide (0<k ∧ y=x)) g
      (by simp [g,advance,opsRun,Op.apply,d7,QuotaGroupsMachine.data,Data.list,Data.right]) ((he.frame 8 (by decide)).trans h8)
      ((hg.frame 9 (by decide)).trans d9) g10
    refine ⟨out,_,Exec.loop_pair h7 he ho,?_,?_,?_⟩
    · have := bound x (by simp); rw [List.length_cons,Nat.succ_mul xs.length]; omega
    · have eq : k-1-xs.length=k-(x::xs).length := by simp; omega
      simpa only [eq] using hout
    · cases k <;> simp_all [Bool.or_assoc]

theorem groups_exec (groups : List (List ℕ)) (limit : ℕ) (bound : ∀ x∈groups.flatten, x≤limit)
    (k y : ℕ) (found : Bool) (s : Store 14) (h11 : s 11 = Data.list (groups.map QuotaGroupsMachine.data)) (h8 : s 8 = Data.unary y)
    (h9 : s 9 = Data.bit found) (h10 : s 10 = Data.unary k) :
    ∃ out c, Exec groupLoop s out c ∧ c ≤ groups.length*8+groups.flatten.length*(7*limit+27)+1 ∧
      out 9 = Data.bit (found || decide (y∈groups.flatten.take k)) := by
  induction groups generalizing s k found with
  | nil => exact ⟨s,_,Exec.loop_nil h11,by simp,by simpa using h9⟩
  | cons xs ls ih =>
    let d := opsRun [.left 7 11,.right 11 11] s
    have hd : Exec (opsCode [.left 7 11,.right 11 11]) s d 5 := opsCode_exec ..
    obtain ⟨g,c,hg,hc,g10,g9⟩ := rows_exec xs limit (fun u hu => bound _ (by simp [List.flatten_cons,hu])) k y found d
      (by simp [d,opsRun,Op.apply,h11,Data.list,Data.left]) h8 h9 h10
    have he : Exec groupBody s g _ := Exec.seq hd hg
    obtain ⟨out,v,ho,hv,hout⟩ := ih (fun u hu => bound _ (by simp [List.flatten_cons,hu])) (k-xs.length)
      (found || decide (y∈xs.take k)) g ((hg.frame 11 (by decide)).trans (by simp [d,opsRun,Op.apply,h11,Data.list,Data.right]))
      ((he.frame 8 (by decide)).trans h8) g9 g10
    exact ⟨out,_,Exec.loop_pair h11 he ho,by rw [List.length_cons,List.flatten_cons,List.length_append,Nat.add_mul xs.length]; omega,
      by simpa [List.flatten_cons,List.take_append,Bool.or_assoc] using hout⟩

theorem code_exec (U : Finset ℕ) (ls : List (Finset ℕ)) (k y limit : ℕ) (bound : ∀ x∈U,x≤limit)
    (s : Store 14) (h11 : s 11 = Data.list ((QuotaGroups.groups U ls).map QuotaGroupsMachine.data))
    (h8 : s 8 = Data.unary y) (h10 : s 10 = Data.unary k) :
    ∃ out c, Exec code s out c ∧ c ≤ (ls.length+1)*8+U.card*(7*limit+27)+3 ∧ out 9 = Data.bit (decide (y∈layerQuota k U ls)) := by
  let groups := QuotaGroups.groups U ls
  have hlen (V : Finset ℕ) (zs : List (Finset ℕ)) : (QuotaGroups.groups V zs).length = zs.length+1 := by
    induction zs generalizing V <;> simp_all [QuotaGroups.groups]
  have hm := QuotaGroups.members U ls
  have hg : groups.flatten.length = U.card := (List.toFinset_card_of_nodup (QuotaGroups.distinct U ls)).symm.trans (congrArg card hm)
  let d := (Op.clear (9 : Fin 14)).apply s
  have hd : Exec (.op (.clear 9)) s d 1 := Exec.op _ _
  obtain ⟨out,c,ho,hc,h9⟩ := groups_exec groups limit (fun x hx => bound x (hm ▸ List.mem_toFinset.mpr hx)) k y false d h11 h8 rfl h10
  have he : y∈groups.flatten.take k ↔ y∈layerQuota k U ls := by rw [← QuotaGroups.take_groups]; exact List.mem_toFinset.symm
  exact ⟨out,_,Exec.seq hd ho,by rw [hg,show groups.length=ls.length+1 from hlen ..] at hc; omega,by simpa [he] using h9⟩

end OptimalSorting.QuotaTakeMachine
