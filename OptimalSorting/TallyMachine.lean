import OptimalSorting.ColumnTable

namespace OptimalSorting.TallyMachine
open Model Mask GeneralizedSorting GeneralizedSorting.Machine QueryRAM PhysicalCellMachine CellScanMachine
variable {n D : ℕ} {G : Graph n}

def low {r : ℕ} (hr : r ≤ 26) : Fin r → Fin 26 := Fin.castLE hr
theorem low_inj {r : ℕ} (hr : r ≤ 26) : Function.Injective (low hr) :=
  fun _ _ h => Fin.ext (congrArg (fun j : Fin 26 => j.val) h)

def setup : List (Op 26) := [.left 0 14,.copy 1 15,.right 14 14]
def fetch : Code 26 := .seq (opsCode setup) (.seq (lookupCode.rename (low (by decide))) (.op (.copy 12 2)))

theorem fetch_exec (xs : List Data) (z : ℕ) (zs : List ℕ) (s : Store 26)
    (h14 : s 14 = Data.list ((z::zs).map Data.unary)) (h15 : s 15 = Data.list xs) :
    ∃ t, Exec fetch s t (4*z+13) ∧ t 12 = xs[z]?.getD .nil ∧ t 14 = Data.list (zs.map Data.unary) := by
  let a := opsRun setup s
  have ha : Exec (opsCode setup) s a 7 := opsCode_exec ..
  obtain ⟨u,hu,hu2,_,_⟩ := lookupCode_exec z xs (a ∘ low (by decide))
    (by simp [a,setup,low,opsRun,Op.apply,h14,Data.list,Data.left,Function.comp_apply])
    (by simp [a,setup,low,opsRun,Op.apply,h15,Function.comp_apply])
  obtain ⟨b,hb,hr⟩ := hu.rename _ (low_inj _) a rfl
  let t := (Op.copy (12 : Fin 26) 2).apply b
  have ht : Exec (.op (.copy 12 2)) b t 1 := Exec.op _ _
  refine ⟨t,?_,(show t 12 = b 2 by simp [t,Op.apply]).trans ((congrFun hr 2).trans hu2),
    (ht.frame 14 (by decide)).trans ((hb.frame 14 (by decide)).trans ?_)⟩
  · have hh := Exec.seq ha (Exec.seq hb ht); convert hh using 1; omega
  · simp [a,setup,opsRun,Op.apply,h14,Data.list,Data.right]

def bump : Code 26 := .branch 12 .skip (.branch 2 (.op (.pair 16 17 16)) .skip)

theorem bump_exec (slots : Mask.Slots G (Fin D)) (z : Fin D) (h : Hidden G) (s : Store 26) (k : ℕ)
    (h12 : s 12 = optionData ((slots z).map arcValue)) (h2 : s 2 = Data.bit (agrees h (slots z)))
    (h16 : s 16 = Data.unary k) (h17 : s 17 = .nil) :
    ∃ t c, Exec bump s t c ∧ c ≤ 3 ∧ t 16 = Data.unary (k + if bad h slots z then 1 else 0) := by
  cases hz : slots z with
  | none => exact ⟨s,_,Exec.branch_nil (by simpa [hz,optionData] using h12) (Exec.skip _),by decide,by simpa [bad,hz] using h16⟩
  | some p =>
    obtain ⟨e,b⟩ := p
    have h12' : s 12 = .pair (arcValue (e,b)) .nil := by simpa [hz,optionData] using h12
    by_cases he : h.answer e=b
    · exact ⟨s,_,Exec.branch_pair h12' (Exec.branch_pair (by simpa [hz,agrees,he,Data.bit] using h2)
        (Exec.skip _)),by decide,by simpa [bad,hz,he] using h16⟩
    · have hne : (h.answer e == b) = false := beq_eq_false_iff_ne.mpr he
      exact ⟨_,_,Exec.branch_pair h12' (Exec.branch_nil (by simpa [hz,agrees,hne,Data.bit] using h2)
        (Exec.op (.pair 16 17 16) s)),by decide,by simp [Op.apply,h17,h16,bad,hz,bne_iff_ne.mpr he,Data.unary]⟩

def body : Block 26 := .seq (.base (.pure fetch)) (.seq (askSlot.rename (low (by decide))) (.base (.pure bump)))
def loop : Block 26 := .loop 14 body
def rawBudget (n D k : ℕ) := k*(4*D+2*n+36)+1

theorem loop_exec (slots : Mask.Slots G (Fin D)) (cells : List Data)
    (rep : ∀ z : Fin D, cells[z.val]?.getD .nil = optionData ((slots z).map arcValue)) (h : Hidden G)
    (zs : List (Fin D)) (s : Store 26) (k : ℕ) (h14 : s 14 = Data.list (zs.map fun z => Data.unary z.val))
    (h15 : s 15 = Data.list cells) (h16 : s 16 = Data.unary k) (h17 : s 17 = .nil)
    (tape : ℕ → Fin 2) (i q : ℕ) :
    ∃ out c, BlockExec (Repair.graph G) (fun t => t.answer (Repair.hidden h)) tape 0 1 13 loop s i q out i
      (q+zs.countP (fun z => (slots z).isSome)) c ∧ c ≤ rawBudget n D zs.length ∧
      out 16 = Data.unary (k+zs.countP (bad h slots)) := by
  induction zs generalizing k q s with
  | nil => exact ⟨s,1,BlockExec.loop_nil h14,by simp [rawBudget],by simpa using h16⟩
  | cons z zs ih =>
    obtain ⟨a,ha,h12,h14'⟩ := fetch_exec cells z.val (zs.map Fin.val) s
      (by simpa [List.map_map,Function.comp_def] using h14) h15
    obtain ⟨b,c,hb,hc,hb2⟩ := ask_slot_exec (slots z) (a ∘ low (by decide)) (h12.trans (rep z)) h tape i q
    obtain ⟨d,hd,hr⟩ := hb.rename _ (low_inj _) a rfl
    obtain ⟨f,l,hf,hl,hf16⟩ := bump_exec slots z h d k
      ((hd.frame 12 (by decide)).trans (h12.trans (rep z))) ((congrFun hr 2).trans hb2)
      ((hd.frame 16 (by decide)).trans ((ha.frame 16 (by decide)).trans h16))
      ((hd.frame 17 (by decide)).trans ((ha.frame 17 (by decide)).trans h17))
    have he := BlockExec.seq (.base (.pure ha i)) (BlockExec.seq hd (.base (.pure hf i)))
    have hg14 := (hf.frame 14 (by decide)).trans ((hd.frame 14 (by decide)).trans h14')
    obtain ⟨t,v,ht,hv,ho⟩ := ih f _ (by simpa [List.map_map,Function.comp_def] using hg14)
      ((he.frame 15 (by decide)).trans h15) hf16 ((he.frame 17 (by decide)).trans h17) _
    have hh := BlockExec.loop_pair (r := (14 : Fin 26))
      (show s 14 = .pair (Data.unary z.val) (Data.list (zs.map fun z => Data.unary z.val)) from h14) he ht
    refine ⟨t,1+(1+(4*z.val+13)+(1+c+l))+v,?_,?_,?_⟩
    · simpa only [List.countP_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
    · simp only [rawBudget,List.length_cons,Nat.succ_mul] at hv ⊢; have := z.isLt; omega
    · simpa only [List.countP_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ho

def tallyBlock : Block 26 := .seq (.base (.pure (opsCode [.clear 16,.clear 17]))) loop

theorem tally_exec (slots : Mask.Slots G (Fin D)) (cells : List Data)
    (rep : ∀ z : Fin D, cells[z.val]?.getD .nil = optionData ((slots z).map arcValue)) (h : Hidden G)
    (zs : List (Fin D)) (s : Store 26) (h14 : s 14 = Data.list (zs.map fun z => Data.unary z.val))
    (h15 : s 15 = Data.list cells) (tape : ℕ → Fin 2) (i q : ℕ) :
    ∃ out c, BlockExec (Repair.graph G) (fun t => t.answer (Repair.hidden h)) tape 0 1 13 tallyBlock s i q out i
      (q+zs.countP (fun z => (slots z).isSome)) c ∧ c ≤ rawBudget n D zs.length+6 ∧
      out 16 = Data.unary (zs.countP (bad h slots)) := by
  let ops : List (Op 26) := [.clear 16,.clear 17]
  have ha : Exec (opsCode ops) s (opsRun ops s) 5 := opsCode_exec ..
  obtain ⟨out,c,hc,hb,ho⟩ := loop_exec slots cells rep h zs _ 0
    ((ha.frame 14 (by decide)).trans h14) ((ha.frame 15 (by decide)).trans h15) rfl rfl tape i q
  exact ⟨out,_,BlockExec.seq (.base (.pure ha i)) hc,by omega,by simpa using ho⟩

end OptimalSorting.TallyMachine
