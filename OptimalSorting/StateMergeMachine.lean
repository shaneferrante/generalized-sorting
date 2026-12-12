import OptimalSorting.OrdinaryRoundMachine
import OptimalSorting.PhysicalSetMachine

namespace OptimalSorting.StateMergeMachine
open Model Incidences Finset GeneralizedSorting.Machine
open DenseNodeMachine (edges)
open PredictionMatrixScan (physical)
open EdgeMatrixMachine (matrix)
open OrdinaryRoundMachine (State decode)
open PredictionMergeMachine (build combine)
variable {n : ℕ} {G : Graph n}

def merge (old fresh : State G) : State G :=
  (fresh.1∩old.1,(old.2 \ physical old.1)∪(fresh.2∩physical old.1))

theorem decode_merge (old fresh : State G) : decode (merge old fresh)=Preparation.merge (decode old) (decode fresh) := by
  unfold decode merge Preparation.merge
  congr 1
  funext e
  simp only [mem_union,mem_sdiff,mem_inter,PredictionMatrixScan.mem_physical]
  by_cases h : e∈old.1 <;> simp [h]

def remove : Code 76 := .seq (build 66) (.seq (.op (.copy 69 8)) (combine .diff 65))
def insertNew : Code 76 := .seq (opsCode [.copy 70 51,.copy 8 69]) (.seq (combine .inter 67)
  (.seq (.op (.copy 8 51)) (combine .union 70)))
def pending : Code 76 := .seq (opsCode [.copy 71 51,.copy 65 66,.copy 66 68]) (PhysicalSetMachine.code true)
def code : Code 76 := .seq remove (.seq insertNew pending)
def budget (n f y : ℕ) := PredictionMergeMachine.buildBudget n f+3*PredictionMergeMachine.combineBudget n+
  PhysicalSetMachine.budget n y f+23

set_option maxRecDepth 18000 in
theorem code_exec (old fresh : State G) (s : Store 76) (hn : s 64=Data.unary n) (h65 : s 65=matrix old.2)
    (h66 : s 66=edges old.1) (h67 : s 67=matrix fresh.2) (h68 : s 68=edges fresh.1) :
    ∃ t c, Exec code s t c ∧ c≤budget n old.1.card fresh.1.card ∧ t 22=edges (merge old fresh).1 ∧ t 71=matrix (merge old fresh).2 := by
  obtain ⟨a,c,ha,ca,a8⟩ := PredictionMergeMachine.build_exec 66 (by decide) ((edgeList old.1).map Subtype.val) s hn h66
  rw [PredictionMatrixScan.physical_list] at a8
  let d := (Op.copy (69:Fin 76) 8).apply a
  have hd : Exec (.op (.copy 69 8)) a d 1 := .op _ _
  obtain ⟨b,k,hb,cb,b51⟩ := PredictionMergeMachine.combine_exec .diff 65 old.2 (physical old.1) d ((ha.frame 64 (by decide)).trans hn)
    ((ha.frame 65 (by decide)).trans h65) a8
  have rm : Exec remove s b _ := Exec.seq ha (Exec.seq hd hb)
  let ops : List (Op 76) := [.copy 70 51,.copy 8 69]
  let f := opsRun ops b
  have hload : Exec (opsCode ops) b f 5 := opsCode_exec ..
  obtain ⟨g,l,hg,cg,g51⟩ := PredictionMergeMachine.combine_exec .inter 67 fresh.2 (physical old.1) f ((rm.frame 64 (by decide)).trans hn)
    ((rm.frame 67 (by decide)).trans h67) ((hb.frame 69 (by decide)).trans a8)
  let x := (Op.copy (8:Fin 76) 51).apply g
  have hx : Exec (.op (.copy 8 51)) g x 1 := .op _ _
  obtain ⟨h,j,hh,ch,h51⟩ := PredictionMergeMachine.combine_exec .union 70 _ _ x ((hg.frame 64 (by decide)).trans ((rm.frame 64 (by decide)).trans hn))
    ((hg.frame 70 (by decide)).trans (show f 70=_ from b51)) g51
  have ins : Exec insertNew b h _ := Exec.seq hload (Exec.seq hg (Exec.seq hx hh))
  let ps : List (Op 76) := [.copy 71 51,.copy 65 66,.copy 66 68]
  let w := opsRun ps h
  have hw : Exec (opsCode ps) h w 7 := opsCode_exec ..
  obtain ⟨t,p,ht,ct,t22⟩ := PhysicalSetMachine.code_exec true fresh.1 old.1 w ((ins.frame 64 (by decide)).trans ((rm.frame 64 (by decide)).trans hn))
    ((ins.frame 66 (by decide)).trans ((rm.frame 66 (by decide)).trans h66)) ((ins.frame 68 (by decide)).trans ((rm.frame 68 (by decide)).trans h68))
  rw [List.length_map,edgeList_length] at ca
  exact ⟨t,_,Exec.seq rm (Exec.seq ins (Exec.seq hw ht)),by unfold budget; omega,t22,(ht.frame 71 (by decide)).trans h51⟩

theorem cost_poly : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (a b : State G), budget n a.1.card b.1.card≤P.eval n := by
  open Polynomial in
    let m : Polynomial ℕ := X^2
    let list := 4*X+15+m*(32*X+58)
    let mat : Polynomial ℕ := X*(X*(16*X+66+8)+12)+11+8
    refine ⟨list+3*mat+(list+m*(8*X+41)+12)+23,?_⟩
    intro n G a b; have ha := Partial.edge_count a.1; have hb := Partial.edge_count b.1
    simp only [budget,PhysicalSetMachine.budget,PredictionMergeMachine.buildBudget,PredictionMergeMachine.combineBudget,
      matrixScanBudget,m,list,mat,eval_add,eval_mul,eval_X,eval_pow,eval_ofNat]
    gcongr

end OptimalSorting.StateMergeMachine
