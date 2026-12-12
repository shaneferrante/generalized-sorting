import OptimalSorting.SplitRAM

/-! Physical cell lookup over parallel row, column, mask, and predicted-arc lists. -/
namespace OptimalSorting.CellScanMachine
open GeneralizedSorting GeneralizedSorting.Machine

def regs : Fin 4 → Fin 14 := Fin.castLE (by decide)
theorem regs_inj : Function.Injective regs := by decide

def equal (src key : Fin 14) : Code 14 := .seq (opsCode [.left 0 src,.copy 1 key]) (equalityCode.rename regs)

theorem equal_exec (src key : Fin 14) (hk : key ≠ 0) (x u : ℕ) (tail : Data) (s : Store 14)
    (hx : s src = .pair (Data.unary x) tail) (hu : s key = Data.unary u) :
    ∃ t c, Exec (equal src key) s t c ∧ c ≤ 7*x+16 ∧ t 2 = Data.bit (decide (x=u)) := by
  let ops : List (Op 14) := [.left 0 src,.copy 1 key]
  let a := opsRun ops s
  have ha : Exec (opsCode ops) s a 5 := opsCode_exec ..
  obtain ⟨b,c,hb,hc,ho⟩ := equalityCode_exec x u (a ∘ regs)
    (by simp [regs,Function.comp_apply,a,ops,opsRun,Op.apply,hx,Data.left])
    (by simp [regs,Function.comp_apply,a,ops,opsRun,Op.apply,hk,hu])
  obtain ⟨t,ht,hr⟩ := hb.rename _ regs_inj a rfl
  exact ⟨t,_,Exec.seq ha ht,by omega,(congrFun hr 2).trans ho⟩

def andThen (c : Code 14) : Code 14 := .branch 2 .skip c

theorem andThen_exec (c : Code 14) (p q : Bool) (B : ℕ) (s : Store 14) (h2 : s 2 = Data.bit p)
    (run : p=true → ∃ t k, Exec c s t k ∧ k≤B ∧ t 2 = Data.bit q) (hB : 1≤B) :
    ∃ t k, Exec (andThen c) s t k ∧ k≤B+1 ∧ t 2 = Data.bit (p && q) := by
  cases p with
  | false => exact ⟨s,2,Exec.branch_nil h2 (Exec.skip _),by omega,h2⟩
  | true =>
    obtain ⟨t,k,ht,hk,ho⟩ := run rfl
    exact ⟨t,_,Exec.branch_pair h2 ht,by omega,by simpa using ho⟩

def test : Code 14 := .seq (.op (.left 2 8)) (.seq (andThen (equal 6 10)) (andThen (equal 7 11)))

theorem test_exec (r c u y : ℕ) (active : Bool) (rs cs flags : Data) (s : Store 14)
    (h6 : s 6 = .pair (Data.unary r) rs) (h7 : s 7 = .pair (Data.unary c) cs)
    (h8 : s 8 = .pair (Data.bit active) flags) (h10 : s 10 = Data.unary u) (h11 : s 11 = Data.unary y) :
    ∃ t k, Exec test s t k ∧ k≤7*r+7*c+37 ∧ t 2 = Data.bit ((active && decide (r=u)) && decide (c=y)) := by
  let a := (Op.left (2 : Fin 14) 8).apply s
  have ha : Exec (.op (.left 2 8)) s a 1 := Exec.op _ _
  obtain ⟨b,k,hb,hk,hb2⟩ := andThen_exec (equal 6 10) active (decide (r=u)) (7*r+16) a
    (by simp [a,Op.apply,h8,Data.left]) (fun _ => equal_exec 6 10 (by decide) r u _ a
      ((ha.frame 6 (by decide)).trans h6) ((ha.frame 10 (by decide)).trans h10)) (by omega)
  obtain ⟨t,z,ht,hz,ho⟩ := andThen_exec (equal 7 11) _ (decide (c=y)) (7*c+16) b hb2
    (fun _ => equal_exec 7 11 (by decide) c y _ b ((hb.frame 7 (by decide)).trans ((ha.frame 7 (by decide)).trans h7))
      ((hb.frame 11 (by decide)).trans ((ha.frame 11 (by decide)).trans h11))) (by omega)
  exact ⟨t,_,Exec.seq ha (Exec.seq hb ht),by omega,ho⟩

def advance : List (Op 14) := [.right 6 6,.right 7 7,.right 8 8,.right 9 9]
def found : List (Op 14) := [.left 0 9,.pair 12 0 13,.clear 6]
def body : Code 14 := .seq test (.branch 2 (opsCode advance) (opsCode found))
def loop : Code 14 := .loop 6 body

def optionData : Option Data → Data
  | none => .nil
  | some x => .pair x .nil

def matchCell {α : Type} (row col : α → ℕ) (live : α → Bool) (u y : ℕ) (j : α) :=
  (live j && decide (row j=u)) && decide (col j=y)

def listData {α : Type} (f : α → Data) (xs : List α) := Data.list (xs.map f)

theorem loop_exec {α : Type} (row col : α → ℕ) (live : α → Bool) (value : α → Data) (u y B : ℕ)
    (xs : List α) (hB : ∀ j∈xs, row j≤B ∧ col j≤B) (s : Store 14)
    (h6 : s 6 = listData (fun j => Data.unary (row j)) xs) (h7 : s 7 = listData (fun j => Data.unary (col j)) xs)
    (h8 : s 8 = listData (fun j => Data.bit (live j)) xs) (h9 : s 9 = listData value xs)
    (h10 : s 10 = Data.unary u) (h11 : s 11 = Data.unary y) (h12 : s 12 = .nil) (h13 : s 13 = .nil) :
    ∃ t k, Exec loop s t k ∧ k ≤ xs.length*(14*B+49)+1 ∧
      t 12 = optionData ((xs.find? (matchCell row col live u y)).map value) := by
  induction xs generalizing s with
  | nil => exact ⟨s,1,Exec.loop_nil h6,by simp,h12⟩
  | cons j js ih =>
    obtain ⟨a,c,ha,hc,h2⟩ := test_exec (row j) (col j) u y (live j) _ _ _ s h6 h7 h8 h10 h11
    have ⟨hr,hc'⟩ := hB j (by simp)
    have h9' := (ha.frame 9 (by decide)).trans h9
    cases hm : matchCell row col live u y j with
    | true =>
      let t := opsRun found a
      have ht : Exec (opsCode found) a t 7 := opsCode_exec ..
      have ht6 : t 6 = .nil := by simp [t,found,opsRun,Op.apply]
      have hbody : Exec body s t (1+c+(1+7)) :=
        Exec.seq ha (Exec.branch_pair (h2.trans (congrArg Data.bit hm)) ht)
      have ha13 := (ha.frame 13 (by decide)).trans h13
      refine ⟨t,_,Exec.loop_pair h6 hbody (Exec.loop_nil ht6),?_,?_⟩
      · rw [List.length_cons,Nat.succ_mul js.length]; omega
      · simp [List.find?,hm,t,found,opsRun,Op.apply,ha13,h9',listData,Data.left,Data.list,optionData]
    | false =>
      let t := opsRun advance a
      have ht : Exec (opsCode advance) a t 9 := opsCode_exec ..
      have hbody : Exec body s t (1+c+(1+9)) :=
        Exec.seq ha (Exec.branch_nil (h2.trans (congrArg Data.bit hm)) ht)
      have h6' := (ha.frame 6 (by decide)).trans h6
      have h7' := (ha.frame 7 (by decide)).trans h7
      have h8' := (ha.frame 8 (by decide)).trans h8
      obtain ⟨out,k,ho,hk,h12'⟩ := ih (fun z hz => hB z (List.mem_cons_of_mem _ hz)) t
        (by simp [t,advance,opsRun,Op.apply,h6',listData,Data.list,Data.right])
        (by simp [t,advance,opsRun,Op.apply,h7',listData,Data.list,Data.right])
        (by simp [t,advance,opsRun,Op.apply,h8',listData,Data.list,Data.right])
        (by simp [t,advance,opsRun,Op.apply,h9',listData,Data.list,Data.right])
        ((hbody.frame 10 (by decide)).trans h10) ((hbody.frame 11 (by decide)).trans h11)
        ((ht.frame 12 (by decide)).trans ((ha.frame 12 (by decide)).trans h12))
        ((hbody.frame 13 (by decide)).trans h13)
      exact ⟨out,_,Exec.loop_pair h6 hbody ho,by rw [List.length_cons,Nat.succ_mul js.length]; omega,
        by simpa [List.find?,hm] using h12'⟩

def code : Code 14 := .seq (opsCode [.clear 12,.clear 13]) loop

theorem code_exec {α : Type} (row col : α → ℕ) (live : α → Bool) (value : α → Data) (u y B : ℕ)
    (xs : List α) (hB : ∀ j∈xs, row j≤B ∧ col j≤B) (s : Store 14)
    (h6 : s 6 = listData (fun j => Data.unary (row j)) xs) (h7 : s 7 = listData (fun j => Data.unary (col j)) xs)
    (h8 : s 8 = listData (fun j => Data.bit (live j)) xs) (h9 : s 9 = listData value xs)
    (h10 : s 10 = Data.unary u) (h11 : s 11 = Data.unary y) :
    ∃ t k, Exec code s t k ∧ k ≤ xs.length*(14*B+49)+7 ∧
      t 12 = optionData ((xs.find? (matchCell row col live u y)).map value) := by
  let ops : List (Op 14) := [.clear 12,.clear 13]
  let a := opsRun ops s
  have ha : Exec (opsCode ops) s a 5 := opsCode_exec ..
  obtain ⟨t,c,ht,hc,ho⟩ := loop_exec row col live value u y B xs hB a
    ((ha.frame 6 (by decide)).trans h6) ((ha.frame 7 (by decide)).trans h7)
    ((ha.frame 8 (by decide)).trans h8) ((ha.frame 9 (by decide)).trans h9)
    ((ha.frame 10 (by decide)).trans h10) ((ha.frame 11 (by decide)).trans h11) rfl rfl
  exact ⟨t,_,Exec.seq ha ht,by omega,ho⟩

end OptimalSorting.CellScanMachine
