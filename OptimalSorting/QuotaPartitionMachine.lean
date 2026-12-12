import OptimalSorting.QuotaGroups
import OptimalSorting.PredecessorColumnMachine

namespace OptimalSorting.QuotaPartitionMachine
open Finset GeneralizedSorting.Machine SparseMark SearchProgram.Layout
def low {r : ℕ} (h : r≤21) : Fin r → Fin 21 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤21) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 21 => j.val) e)

def next : List (Op 21) := [.left 10 14,.right 14 14]
def distribute : Code 21 := .branch 11 (.op (.pair 15 10 15)) (.op (.pair 16 10 16))
def body : Code 21 := .seq (opsCode next) (.seq ((WitnessProbeMachine.readAt 8 11).rename (low (by decide))) distribute)
def loop : Code 21 := .loop 14 body

theorem loop_exec (xs : List ℕ) (limit : ℕ) (bound : ∀ x∈xs, x≤limit) (L : Finset ℕ) (bs : List Bool)
    (rep : WitnessFilterMachine.Represents bs L) (no yes : List Data) (s : Store 21)
    (h8 : s 8 = bitmap bs) (h14 : s 14 = Data.list (xs.map Data.unary)) (h15 : s 15 = Data.list no) (h16 : s 16 = Data.list yes) :
    ∃ out c, Exec loop s out c ∧ c≤xs.length*(4*limit+21)+1 ∧
      out 15 = Data.list ((((xs.filter (fun x => decide (x∉L))).map Data.unary).reverse) ++ no) ∧
      out 16 = Data.list ((((xs.filter (fun x => decide (x∈L))).map Data.unary).reverse) ++ yes) := by
  induction xs generalizing no yes s with
  | nil => exact ⟨s,_,Exec.loop_nil h14,by simp,by simpa using h15,by simpa using h16⟩
  | cons x xs ih =>
    let d := opsRun next s
    have hd : Exec (opsCode next) s d 5 := opsCode_exec ..
    have d10 : d 10 = Data.unary x := by simp [d,next,opsRun,Op.apply,h14,Data.list,Data.left]
    have d14 : d 14 = Data.list (xs.map Data.unary) := by simp [d,next,opsRun,Op.apply,h14,Data.list,Data.right]
    obtain ⟨v,hv,v11⟩ := WitnessProbeMachine.read_exec 8 11 (by decide) x (bs.map Data.bit) (d ∘ low (by decide)) d10
      ((hd.frame 8 (by decide)).trans h8)
    obtain ⟨g,hg,r⟩ := hv.rename _ (low_inj _) d rfl
    have g11 := (congrFun r 11).trans (v11.trans (PredecessorColumnMachine.lookup_bit bs L rep x))
    have g10 := (hg.frame 10 (by decide)).trans d10
    have hpre := Exec.seq hd hg
    have g15 := (hpre.frame 15 (by decide)).trans h15
    have g16 := (hpre.frame 16 (by decide)).trans h16
    let no' := if x∈L then no else Data.unary x :: no
    let yes' := if x∈L then Data.unary x :: yes else yes
    obtain ⟨f,hf,f15,f16⟩ : ∃ f, Exec distribute g f 2 ∧ f 15 = Data.list no' ∧ f 16 = Data.list yes' := by
      by_cases hx : x∈L
      · exact ⟨_,Exec.branch_pair (by simpa only [decide_eq_true hx] using g11) (Exec.op _ g),
          by simpa [Op.apply,no',hx] using g15,by simp [Op.apply,yes',hx,g16,g10,Data.list]⟩
      · exact ⟨_,Exec.branch_nil (by simpa only [decide_eq_false hx] using g11) (Exec.op _ g),
          by simp [Op.apply,no',hx,g15,g10,Data.list],by simpa [Op.apply,yes',hx] using g16⟩
    have he : Exec body s f _ := Exec.seq hd (Exec.seq hg hf)
    obtain ⟨out,k,ho,hk,hn,hy⟩ := ih (fun u hu => bound _ (.tail _ hu)) no' yes' f
      ((he.frame 8 (by decide)).trans h8) ((hf.frame 14 (by decide)).trans ((hg.frame 14 (by decide)).trans d14)) f15 f16
    refine ⟨out,_,Exec.loop_pair h14 he ho,?_,?_,?_⟩
    · have := bound x (by simp); rw [List.length_cons,Nat.succ_mul xs.length]; omega
    · by_cases hx : x∈L <;> simpa [hx,no'] using hn
    · by_cases hx : x∈L <;> simpa [hx,yes'] using hy

def prep : Code 21 := .seq (.op (.copy 6 18)) (.seq (LabelBitmapMachine.code.rename (low (by decide)))
  (opsCode [.copy 8 1,.clear 15,.clear 16,.clear 19,.clear 20]))
def noRegs : Fin 5 → Fin 21 := ![0,19,1,15,2]
def yesRegs : Fin 5 → Fin 21 := ![0,20,1,16,2]
theorem no_inj : Function.Injective noRegs := by decide
theorem yes_inj : Function.Injective yesRegs := by decide
def code : Code 21 := .seq prep (.seq loop (.seq (restoreLoop.rename noRegs) (restoreLoop.rename yesRegs)))
def budget (limit rows label : ℕ) := label*(14*limit+16)+rows*(4*limit+33)+39
def rowData (U : Finset ℕ) := Data.list ((sortRows U).map Data.unary)

theorem code_exec (U L : Finset ℕ) (limit : ℕ) (boundU : ∀ u∈U,u≤limit) (boundL : ∀ u∈L,u≤limit)
    (s : Store 21) (h14 : s 14 = rowData U) (h18 : s 18 = rowData L) :
    ∃ out c, Exec code s out c ∧ c≤budget limit U.card L.card ∧ out 19 = rowData (U \ L) ∧ out 20 = rowData (U∩L) := by
  let d := (Op.copy (6 : Fin 21) 18).apply s
  have hd : Exec (.op (.copy 6 18)) s d 1 := Exec.op _ _
  obtain ⟨v,c,bs,hv,hc,v1,_,rep⟩ := LabelBitmapMachine.code_exec (sortRows L) limit (fun u hu => boundL _ ((mem_sort _).mp hu)) (d ∘ low (by decide))
    (by simpa [d,Op.apply,Function.comp_apply,low,rowData] using h18)
  obtain ⟨g,hg,r⟩ := hv.rename _ (low_inj _) d rfl
  let ops : List (Op 21) := [.copy 8 1,.clear 15,.clear 16,.clear 19,.clear 20]
  let b := opsRun ops g
  have hb : Exec (opsCode ops) g b 11 := opsCode_exec ..
  have hp : Exec prep s b _ := Exec.seq hd (Exec.seq hg hb)
  obtain ⟨f,k,hf,hk,f15,f16⟩ := loop_exec (sortRows U) limit (fun u hu => boundU _ ((mem_sort _).mp hu)) L bs
    (by simpa [sortRows] using rep) [] [] b (by simpa [b,ops,opsRun,Op.apply] using (congrFun r 1).trans v1)
    ((hp.frame 14 (by decide)).trans h14) rfl rfl
  have noEq : (sortRows U).filter (fun x => decide (x∉L)) = sortRows (U \ L) := by
    rw [QuotaGroups.filter_sort]; congr 1; ext; simp
  have yesEq : (sortRows U).filter (fun x => decide (x∈L)) = sortRows (U∩L) := by
    rw [QuotaGroups.filter_sort]; congr 1; ext; simp
  rw [noEq,List.append_nil] at f15
  rw [yesEq,List.append_nil] at f16
  obtain ⟨v,hv,_,v1,_,_⟩ := restoreLoop_exec ((sortRows (U \ L)).map Data.unary).reverse [] (f ∘ noRegs)
    f15 (by simpa [noRegs,b,ops,opsRun,Op.apply,Data.list] using hf.frame 19 (by decide))
  obtain ⟨z,hz,r⟩ := hv.rename _ no_inj f rfl
  have z19 : z 19 = rowData (U \ L) := by simpa [rowData] using (congrFun r 1).trans v1
  obtain ⟨v,hv,_,v1,_,_⟩ := restoreLoop_exec ((sortRows (U∩L)).map Data.unary).reverse [] (z ∘ yesRegs)
    ((hz.frame 16 (by decide)).trans f16) (by simpa [yesRegs,b,ops,opsRun,Op.apply,Data.list] using (hz.frame 20 (by decide)).trans (hf.frame 20 (by decide)))
  obtain ⟨out,ho,rr⟩ := hv.rename _ yes_inj z rfl
  have hno := card_le_card (sdiff_subset : U \ L⊆U)
  have hyes := card_le_card (inter_subset_left : U∩L⊆U)
  refine ⟨out,_,Exec.seq hp (Exec.seq hf (Exec.seq hz ho)),?_,(ho.frame 19 (by decide)).trans z19,
    by simpa [rowData] using (congrFun rr 1).trans v1⟩
  simp only [List.length_reverse,List.length_map,sortRows,length_sort] at hk hc ⊢
  unfold budget; rw [show 4*limit+33=4*limit+21+12 by omega,Nat.mul_add U.card]; omega

end OptimalSorting.QuotaPartitionMachine
