import OptimalSorting.PredictionMergeMachine

namespace OptimalSorting.PhysicalSetMachine
open Model Incidences Finset GeneralizedSorting.Machine
open DenseNodeMachine (edges low low_inj)
open PredictionMatrixScan (physical)
open EdgeMatrixMachine (matrix arcList)
variable {n : ℕ} {G : Graph n}

def action (keep : Bool) := if keep then PredictionMatrixScan.Action.keep else .drop
def applyMask (keep : Bool) : Code 76 := .seq (.op (.copy 24 66)) ((PredictionMatrixScan.code (action keep)).rename (low (by decide)))

theorem apply_exec (keep : Bool) (F U : Finset (Edge G)) (s : Store 76) (h8 : s 8=matrix (physical U)) (hf : s 66=edges F) :
    ∃ t c, Exec (applyMask keep) s t c ∧ c≤F.card*(8*n+41)+11 ∧ t 22=edges (if keep then F∩U else F \ U) := by
  let d := (Op.copy (24:Fin 76) 66).apply s
  have hd : Exec (.op (.copy 24 66)) s d 1 := .op _ _
  obtain ⟨u,c,hu,hc,u22⟩ := PredictionMatrixScan.code_exec (action keep) (physical U) ((edgeList F).map Subtype.val)
    (d ∘ low (r:=26) (by decide)) (by exact h8) (by exact hf)
  obtain ⟨t,ht,r⟩ := hu.rename _ (low_inj _) d rfl
  rw [List.length_map,edgeList_length] at hc
  exact ⟨t,_,Exec.seq hd ht,by omega,(congrFun r 22).trans (u22.trans (congrArg arcList (PredictionMatrixScan.select_list keep F U)))⟩

def code (keep : Bool) : Code 76 := .seq (PredictionMergeMachine.build 65) (applyMask keep)
def budget (n m k : ℕ) := PredictionMergeMachine.buildBudget n k+m*(8*n+41)+12

theorem code_exec (keep : Bool) (F U : Finset (Edge G)) (s : Store 76) (hn : s 64=Data.unary n) (hU : s 65=edges U)
    (hf : s 66=edges F) : ∃ t c, Exec (code keep) s t c ∧ c≤budget n F.card U.card ∧ t 22=edges (if keep then F∩U else F \ U) := by
  obtain ⟨a,k,ha,hk,a8⟩ := PredictionMergeMachine.build_exec 65 (by decide) ((edgeList U).map Subtype.val) s hn hU
  rw [PredictionMatrixScan.physical_list] at a8
  obtain ⟨t,c,ht,hc,t22⟩ := apply_exec keep F U a a8 ((ha.frame 66 (by decide)).trans hf)
  rw [List.length_map,edgeList_length] at hk
  exact ⟨t,_,Exec.seq ha ht,by unfold budget; omega,t22⟩

def addSet : Code 76 := .seq (.op (.copy 24 67)) ((Code.loop 24 EdgeMatrixMachine.insertOne).rename (low (by decide)))
def unite : Code 76 := .seq (PredictionMergeMachine.build 65) (.seq addSet (applyMask true))
def unionBudget (n m j k : ℕ) := budget n m j + k*(32*n+58)+4

theorem unite_exec (F J B : Finset (Edge G)) (s : Store 76) (hn : s 64=Data.unary n)
    (hJ : s 65=edges J) (hF : s 66=edges F) (hB : s 67=edges B) :
    ∃ t c, Exec unite s t c ∧ c≤unionBudget n F.card J.card B.card ∧ t 22=edges (F∩(J∪B)) := by
  obtain ⟨a,k,ha,hk,a8⟩ := PredictionMergeMachine.build_exec 65 (by decide) ((edgeList J).map Subtype.val) s hn hJ
  rw [PredictionMatrixScan.physical_list] at a8
  let d := (Op.copy (24:Fin 76) 67).apply a
  have hd : Exec (.op (.copy 24 67)) a d 1 := .op _ _
  obtain ⟨u,l,hu,hl,u8⟩ := EdgeMatrixMachine.scan ((edgeList B).map Subtype.val) (physical J) (d ∘ low (r:=26) (by decide))
    (by exact a8) (by exact (ha.frame 67 (by decide)).trans hB)
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) d rfl
  have merge : physical B ∪ physical J=physical (J∪B) := by simp [physical,image_union,union_comm]
  rw [PredictionMatrixScan.physical_list,merge] at u8
  obtain ⟨t,c,ht,hc,t22⟩ := apply_exec true F (J∪B) b ((congrFun r 8).trans u8) ((hb.frame 66 (by decide)).trans ((ha.frame 66 (by decide)).trans hF))
  rw [List.length_map,edgeList_length] at hk hl
  exact ⟨t,_,Exec.seq ha (Exec.seq (Exec.seq hd hb) ht),by unfold unionBudget budget; omega,t22⟩

end OptimalSorting.PhysicalSetMachine
