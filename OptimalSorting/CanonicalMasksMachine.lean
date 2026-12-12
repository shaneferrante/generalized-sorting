import OptimalSorting.CanonicalChoice
import OptimalSorting.TraversalStepMachine

namespace OptimalSorting.CanonicalMasksMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine
open PhysicalCellMachine SearchProgram.Layout TraversalStepMachine SparseMark
variable {n : ℕ} {G : Graph n}

def lift {r : ℕ} (h : r≤38) : Fin r → Fin 38 := Fin.castLE h
theorem lift_inj {r : ℕ} (h : r≤38) : Function.Injective (lift h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 38 => j.val) e)

structure Inputs (a : Incidences.Array G) (R : Finset ℕ) (rev : Bool) (quota : ℕ) (A T S : Finset ℕ) (s : Store 38) : Prop where
  tables : Tables a R rev (s ∘ lift (by decide))
  quotaVal : s 30 = Data.unary quota
  chosen : MaskAt (s 28) A (B n a.edges.length)
  touched : MaskAt (s 27) T (B n a.edges.length)
  target : MaskAt (s 32) S (B n a.edges.length)

theorem Inputs.transport {a : Incidences.Array G} {R : Finset ℕ} {rev : Bool} {quota : ℕ} {A T S : Finset ℕ}
    {s out : Store 38} (hs : Inputs a R rev quota A T S s)
    (keep : ∀ j : Fin 38, j.val ∈ ([22,23,24,25,27,28,30,32] : List ℕ) → out j = s j) :
    Inputs a R rev quota A T S out :=
  ⟨⟨(keep 22 (by decide)).trans hs.tables.rows,(keep 23 (by decide)).trans hs.tables.cols,(keep 24 (by decide)).trans hs.tables.live,
    (keep 25 (by decide)).trans hs.tables.arcs⟩,(keep 30 (by decide)).trans hs.quotaVal,keep 28 (by decide) ▸ hs.chosen,
    keep 27 (by decide) ▸ hs.touched,keep 32 (by decide) ▸ hs.target⟩

def prep : List (Op 38) := [.right 31 31,.copy 26 31]
def checkTarget : Code 38 := .seq (opsCode [.pair 33 2 33,.copy 8 32,.copy 10 26]) (.seq
  ((WitnessProbeMachine.readAt 8 12).rename (lift (by decide))) (.branch 11 .skip (.op (.clear 12))))
def body : Code 38 := .seq (opsCode prep) (.seq (test.rename (lift (by decide))) (.seq checkTarget (.op (.pair 34 12 34))))
def loop : Code 38 := .loop 31 body
def bits (f : ℕ → Bool) (k : ℕ) := (List.range k).map f
def unitCost (n m quota : ℕ) := testCost n m quota+4*B n m+36
def code : Code 38 := .seq (opsCode [.clear 33,.clear 34]) loop

theorem target_exec (limit y : ℕ) (A S : Finset ℕ) (active : Bool) (acc : List Bool) (s : Store 38)
    (hy : s 26 = Data.unary y) (hS : MaskAt (s 32) S limit) (h11 : s 11 = Data.bit (decide (y∈A)))
    (h2 : s 2 = Data.bit active) (h33 : s 33 = bitmap acc) :
    ∃ out c, Exec checkTarget s out c ∧ c≤4*y+22 ∧ out 12 = Data.bit (decide (y∈S \ A)) ∧ out 33 = bitmap (active::acc) := by
  obtain ⟨bs,hbs,_,rep⟩ := hS
  let d := opsRun [.pair 33 2 33,.copy 8 32,.copy 10 26] s
  have hd : Exec (opsCode [.pair 33 2 33,.copy 8 32,.copy 10 26]) s d 7 := opsCode_exec ..
  obtain ⟨v,hv,v12⟩ := WitnessProbeMachine.read_exec 8 12 (by decide) y (bs.map Data.bit) (d ∘ lift (by decide))
    (by simp [d,opsRun,Op.apply,Function.comp_apply,lift,hy]) (by simp [d,opsRun,Op.apply,Function.comp_apply,lift,hbs,bitmap])
  obtain ⟨g,hg,r⟩ := hv.rename _ (lift_inj _) d rfl
  have g12 := (congrFun r 12).trans (v12.trans (PredecessorColumnMachine.lookup_bit _ _ rep _))
  have g11 := (hg.frame 11 (by decide)).trans ((hd.frame 11 (by decide)).trans h11)
  have g33 : g 33 = bitmap (active::acc) := (hg.frame 33 (by decide)).trans (by simp [d,opsRun,Op.apply,h2,h33,bitmap,Data.list])
  by_cases ha : y∈A
  · exact ⟨_,_,Exec.seq hd (Exec.seq hg (Exec.branch_pair (by simpa only [decide_eq_true ha] using g11) (Exec.op (.clear 12) g))),
      by omega,by simp [Op.apply,ha,Data.bit],g33⟩
  · exact ⟨g,_,Exec.seq hd (Exec.seq hg (Exec.branch_nil (by simpa only [decide_eq_false ha] using g11) (Exec.skip g))),
      by omega,by simpa [ha] using g12,g33⟩

set_option maxRecDepth 20000 in
private theorem keeps : ∀ j : Fin 38, j.val ∈ ([22,23,24,25,27,28,30,32] : List ℕ) → j ∉ body.writes := by decide

set_option maxRecDepth 20000 in
theorem loop_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota k : ℕ)
    (A T S : Finset ℕ) (bound : k≤B n a.edges.length+1) (xs ys : List Bool) (s : Store 38) (hs : Inputs a R rev quota A T S s)
    (h31 : s 31 = Data.unary k) (h33 : s 33 = bitmap xs) (h34 : s 34 = bitmap ys) :
    let p := a.layout R hr rev quota
    ∃ out c, Exec loop s out c ∧ c≤k*unitCost n a.edges.length quota+1 ∧
      out 33 = bitmap (bits (fun y => decide (p.active A T y)) k ++ xs) ∧
      out 34 = bitmap (bits (fun y => decide (y∈S \ A)) k ++ ys) := by
  induction k generalizing s xs ys with
  | zero => exact ⟨s,_,Exec.loop_nil h31,by simp,by simpa [bits] using h33,by simpa [bits] using h34⟩
  | succ k ih =>
    let p := a.layout R hr rev quota
    let ac := decide (p.active A T k)
    let flag := decide (k∈S \ A)
    let d := opsRun prep s
    have hd : Exec (opsCode prep) s d 5 := opsCode_exec ..
    have d26 : d 26 = Data.unary k := by simp [d,prep,opsRun,Op.apply,h31,Data.unary,Data.right]
    have d31 : d 31 = Data.unary k := by simp [d,prep,opsRun,Op.apply,h31,Data.unary,Data.right]
    have save : ∀ j : Fin 38, j.val ∈ ([22,23,24,25,27,28,30,32] : List ℕ) → j ∉ (opsCode prep).writes := by decide
    have ds := hs.transport (fun j hj => hd.frame j (save j hj))
    have hbnd : k≤B n a.edges.length := by omega
    obtain ⟨v,c,hv,hc,_,v2,v11⟩ := test_exec a R hr rev quota k A T _ ds.tables d26 ds.quotaVal ds.touched ds.chosen hbnd
    obtain ⟨g,hg,r⟩ := hv.rename _ (lift_inj _) d rfl
    obtain ⟨f,l,hf,hl,f12,f33⟩ := target_exec _ k A S ac xs g ((hg.frame 26 (by decide)).trans d26)
      (hg.frame 32 (by decide) ▸ ds.target) ((congrFun r 11).trans v11) ((congrFun r 2).trans v2)
      ((hg.frame 33 (by decide)).trans ((hd.frame 33 (by decide)).trans h33))
    let b := (Op.pair (34 : Fin 38) 12 34).apply f
    have hb : Exec (.op (.pair 34 12 34)) f b 1 := Exec.op _ _
    have he : Exec body s b _ := Exec.seq hd (Exec.seq hg (Exec.seq hf hb))
    have f34 := (hf.frame 34 (by decide)).trans ((hg.frame 34 (by decide)).trans ((hd.frame 34 (by decide)).trans h34))
    obtain ⟨out,u,ho,hu,hout,hout'⟩ := ih (by omega) (ac::xs) (flag::ys) b
      (hs.transport (fun j hj => he.frame j (keeps j hj)))
      ((hb.frame 31 (by decide)).trans ((hf.frame 31 (by decide)).trans ((hg.frame 31 (by decide)).trans d31)))
      ((hb.frame 33 (by decide)).trans f33) (by simp [b,Op.apply,f12,f34,bitmap,Data.list,flag])
    exact ⟨out,_,Exec.loop_pair h31 he ho,by unfold unitCost at *; rw [Nat.succ_mul]; omega,
      by simpa [bits,List.range_succ,ac,p] using hout,by simpa [bits,List.range_succ,flag] using hout'⟩

theorem code_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota M : ℕ) (A T S : Finset ℕ)
    (bound : M≤B n a.edges.length+1) (s : Store 38) (hs : Inputs a R rev quota A T S s) (h31 : s 31 = Data.unary M) :
    let p := a.layout R hr rev quota
    ∃ out c, Exec code s out c ∧ c≤M*unitCost n a.edges.length quota+7 ∧
      out 33 = bitmap (remainingBits (CanonicalChoice.activeColumns M p A T)) ∧ out 34 = bitmap (remainingBits (SearchPrecedence.restrict M (S \ A))) := by
  let d := opsRun [.clear 33,.clear 34] s
  have hd : Exec (opsCode [.clear 33,.clear 34]) s d 5 := opsCode_exec ..
  have ds : Inputs a R rev quota A T S d := ⟨⟨hs.tables.rows,hs.tables.cols,hs.tables.live,hs.tables.arcs⟩,hs.quotaVal,hs.chosen,hs.touched,hs.target⟩
  obtain ⟨out,c,ho,hc,h33,h34⟩ := loop_exec a R hr rev quota M A T S bound [] [] d ds h31 rfl rfl
  have map_bits (f : ℕ → Bool) : bits f M = (List.finRange M).map (fun x => f x.val) := by
    rw [bits,← List.map_coe_finRange,List.map_map]; rfl
  exact ⟨out,_,Exec.seq hd ho,by omega,
    by simpa [remainingBits,CanonicalChoice.activeColumns,map_bits] using h33,
    by simpa [remainingBits,SearchPrecedence.restrict,map_bits] using h34⟩

end OptimalSorting.CanonicalMasksMachine
