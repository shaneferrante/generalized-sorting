import OptimalSorting.DeferredListMachine
import OptimalSorting.TrainingStagesMachine

namespace OptimalSorting.PredictionOutputMachine
open Model Incidences Finset GeneralizedSorting.Machine
open TrainingStagesMachine (low low_inj)
variable {n : ℕ} {G : Graph n}

def packet (F : Finset (Edge G)) (xs : List (Vertex n)) :=
  Data.pair (QueryListMachine.inputList (edgeList F)) (Data.list (xs.map fun v => Data.unary v.val))

def setup : List (Op 75) := [.copy 72 1,.right 9 74,.right 9 9]
def inputs : List (Op 75) := [.left 2 0,.copy 0 9]
def pack : List (Op 75) := [.pair 0 1 73,.copy 1 72,.clear 2,.pair 2 2 2]
def select : Code 75 := .seq (opsCode inputs) (.seq (DeferredListMachine.code.rename (low (by decide))) (opsCode pack))
def code : Code 75 := .branch 2 .skip (.seq (opsCode setup) (.branch 0 (.op (.pair 0 9 73)) select))
def budget (m : ℕ) := 19*m+38

theorem edge_data (es : List (Edge G)) : QueryListMachine.inputList es = CellScanMachine.listData OrderArcMachine.edgeData es := by
  unfold QueryListMachine.inputList CellScanMachine.listData
  rw [List.map_map]
  rfl

theorem failed (s : Store 75) (h2 : s 2=.nil) : Exec code s s 2 := Exec.branch_nil h2 (.skip s)

theorem code_exec (F : Finset (Edge G)) (xs : List (Vertex n)) (D cap start : ℕ)
    (x : OrdinarySequenceMachine.Value (predictArray F (orderPredict xs) D)) (s : Store 75)
    (h74 : s 74=SampledCoarseMachine.input (edgeList F) start) (h73 : s 73=Data.list (xs.map fun v => Data.unary v.val))
    (h0 : s 0=OrdinarySequenceMachine.encode (predictArray F (orderPredict xs) D) x) (h1 : s 1=Data.unary cap) (h2 : s 2=Data.bit true) :
    let a := predictArray F (orderPredict xs) D
    ∃ out c, Exec code s out c ∧ c≤budget F.card ∧ out 0=packet (Partial.finish a x).pending xs ∧
      out 1=Data.unary cap ∧ out 2=Data.bit true := by
  let a := predictArray F (orderPredict xs) D
  let d := opsRun setup s
  have hd : Exec (opsCode setup) s d 7 := opsCode_exec ..
  have d9 : d 9 = QueryListMachine.inputList (edgeList F) := by simp [d,setup,opsRun,Op.apply,h74,SampledCoarseMachine.input,Data.right]
  cases x with
  | none =>
    have d0 : d 0=.nil := h0
    have ho := Exec.branch_pair (a := .skip) h2 (Exec.seq hd (Exec.branch_nil (b:=select) d0 (Exec.op (.pair 0 9 73) d)))
    refine ⟨_,_,ho,by unfold budget; omega,?_,h1,h2⟩
    rw [Partial.finish_failure]
    change Data.pair (d 9) (s 73) = _
    rw [d9,h73]; rfl
  | some U =>
    have d0 : d 0=.pair (PhysicalCellMachine.liveMask a U.val) .nil := h0
    let b := opsRun inputs d
    have hb : Exec (opsCode inputs) d b 5 := opsCode_exec ..
    let drop := fun e : Edge G => decide (a.edges.idxOf e∈U.val)
    have hin : (b ∘ low (r:=8) (by decide)) 2 = CellScanMachine.listData (fun e => Data.bit (drop e)) a.edges := by
      change (d 0).left=_
      rw [d0,Data.left,DeferredListMachine.edgeMask]
    obtain ⟨u,c,hu,hc,hu1⟩ := DeferredListMachine.code_exec OrderArcMachine.edgeData drop a.edges (b ∘ low (by decide))
      (by exact d9.trans (edge_data _)) hin
    obtain ⟨v,hv,r⟩ := hu.rename _ (low_inj _) b rfl
    let out := opsRun pack v
    have hp : Exec (opsCode pack) v out 9 := opsCode_exec ..
    have exec := Exec.branch_pair (a := .skip) h2 (Exec.seq hd (Exec.branch_pair (a:=.op (.pair 0 9 73)) d0 (Exec.seq hb (Exec.seq hv hp))))
    have bound := edgeList_length F
    change c≤19*(edgeList F).length+8 at hc
    have v1 := (congrFun r 1).trans hu1
    change v 1 = _ at v1
    have v72 := (hv.frame 72 (by decide)).trans (show b 72=s 1 from rfl)
    have v73 := (hv.frame 73 (by decide)).trans (show b 73=s 73 from rfl)
    have hedge := DeferredListMachine.pending_list F (orderPredict xs) D U.val
    have pending : a.edges.filter (fun e => !(drop e)) = edgeList (Partial.finish a (some U)).pending := hedge
    refine ⟨out,_,exec,by unfold budget; omega,?_,?_,rfl⟩
    · change Data.pair (v 1) (v 73) = _
      rw [v1,pending,v73,h73,packet,edge_data]
    · exact v72.trans h1

end OptimalSorting.PredictionOutputMachine
