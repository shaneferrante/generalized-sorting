import OptimalSorting.CompletePredictorMachine

namespace OptimalSorting.RepairStateMachine
open Model Incidences Finset GeneralizedSorting Machine
open EdgeMatrixMachine (matrix arcList)
open FillMachine (readDirection)
variable {n : ℕ} {G : Graph n}

def mask (F : Finset (Fin n)) := Data.list ((remainingBits F).map Data.bit)
def certData : RepairCertificate n → Data
  | .none => .nil
  | .single v => .pair .nil (Data.unary v.val)
  | .pair v w => .pair (Data.bit true) (.pair (Data.unary v.val) (Data.unary w.val))

def certs (s : RepairState n) := Data.list ((List.finRange n).map fun v => certData (s.certificates v))
def remains (s : RepairState n) : Finset (Arc n) := univ.filter fun a => a.1∈s.remaining a.2

@[simp] theorem mem_remains (s : RepairState n) (v u : Fin n) : (v,u)∈remains s ↔ v∈s.remaining u := by simp [remains]

structure Holds (P : PredictedEdges (Repair.graph G)) (s : RepairState n) (t : Store 76) : Prop where
  vertices : t 70=Data.unary n
  prediction : t 71=matrix P.arcs
  known : t 72=matrix s.known
  processed : t 73=mask s.processed
  remaining : t 74=matrix (remains s)
  certificates : t 75=certs s

theorem empty_mask : mask (∅ : Finset (Fin n))=Data.unary n := by
  simp [mask,remainingBits,Data.bit,← unary_list]

theorem initial_certs (P : PredictedEdges (Repair.graph G)) : certs (repairInitial P)=Data.unary n := by
  simp [certs,repairInitial,certData,← unary_list]

theorem initial_remaining (P : PredictedEdges (Repair.graph G)) : remains (repairInitial P)=P.arcs := by
  ext ⟨v,u⟩; simp [repairInitial,predictedIncoming]

theorem oriented_prediction (S : Finset (Arc n)) :
    (PredictionMatrixScan.selected .orient S ((edgeList (Repair.allEdges G)).map Subtype.val)).toFinset=
      (Repair.prediction (readDirection (G:=G) S)).arcs := by
  have scan (xs : List (Edge G)) : PredictionMatrixScan.selected .orient S (xs.map Subtype.val)=
      xs.map (Repair.predictArc (readDirection S)) := by
    induction xs with
    | nil => rfl
    | cons e es ih => simp [PredictionMatrixScan.selected,PredictionMatrixScan.emit,Repair.predictArc,readDirection] at ih ⊢; exact ih
  rw [scan]; ext a
  simp [Repair.prediction,edgeList,Repair.allEdges]

def low {r : ℕ} (h : r≤76) : Fin r → Fin 76 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤76) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 76 => j.val) e)

def load : List (Op 76) := [.copy 8 71,.copy 24 69]
def save : List (Op 76) := [.copy 71 8,.copy 74 8,.copy 23 70,.copy 73 70,.copy 75 70]
def initialCode : Code 76 := .seq (opsCode load) (.seq ((PredictionMatrixScan.code .orient).rename (low (by decide)))
  (.seq (opsCode [.copy 23 70,.copy 24 22]) (.seq (EdgeMatrixMachine.code.rename (low (by decide)))
  (.seq (opsCode save) (.seq (QueryListMachine.emptyCode.rename (low (by decide))) (.op (.copy 72 8)))))))

open Polynomial in
noncomputable def initializationBudget : Polynomial ℕ := X^2*(8*X+41)+9+(4*X+9+X^2*(32*X+58))+(4*X+7)+28

theorem initialize_exec (S : Finset (Arc n)) (t : Store 76) (hn : t 70=Data.unary n)
    (hF : t 69=DenseNodeMachine.edges (Repair.allEdges G)) (hS : t 71=matrix S) :
    let P := Repair.prediction (readDirection (G:=G) S)
    ∃ w c, Exec initialCode t w c ∧ c ≤ initializationBudget.eval n ∧ Holds P (repairInitial P) w := by
  let F := Repair.allEdges G
  let xs := (edgeList F).map Subtype.val
  let ys := PredictionMatrixScan.selected .orient S xs
  have len : xs.length=F.card := by simp [xs,edgeList_length]
  have size : xs.length≤n^2 := len ▸ Partial.edge_count F
  have size' : ys.length≤n^2 := (PredictionMatrixScan.selected_length ..).trans size
  let a := opsRun load t
  have ha : Exec (opsCode load) t a 5 := opsCode_exec ..
  obtain ⟨u,k,hu,hk,u22⟩ := PredictionMatrixScan.code_exec .orient S xs (a ∘ low (r:=26) (by decide)) (by exact hS) (by exact hF)
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) a rfl
  let bops : List (Op 76) := [.copy 23 70,.copy 24 22]
  let d := opsRun bops b
  have hd : Exec (opsCode bops) b d 5 := opsCode_exec ..
  obtain ⟨u,l,hu,hl,u8⟩ := EdgeMatrixMachine.code_exec ys (d ∘ low (r:=26) (by decide))
    (by exact (hb.frame 70 (by decide)).trans hn) (by exact (congrFun r 22).trans u22)
  obtain ⟨f,hf,r'⟩ := hu.rename _ (low_inj _) d rfl
  have start := Exec.seq ha (Exec.seq hb (Exec.seq hd hf))
  have f70 := (start.frame 70 (by decide)).trans hn
  have f8 : f 8=matrix (Repair.prediction (readDirection (G:=G) S)).arcs :=
    (congrFun r' 8).trans (u8.trans (congrArg matrix (oriented_prediction S)))
  let g := opsRun save f
  have hg : Exec (opsCode save) f g 11 := opsCode_exec ..
  obtain ⟨u,hu,u8⟩ := QueryListMachine.empty_code (g ∘ low (r:=26) (by decide)) (by exact f70)
  obtain ⟨j,hj,rj⟩ := hu.rename _ (low_inj _) g rfl
  let w := (Op.copy (72:Fin 76) 8).apply j
  have hw : Exec (.op (.copy 72 8)) j w 1 := .op _ _
  refine ⟨w,_,Exec.seq ha (Exec.seq hb (Exec.seq hd (Exec.seq hf (Exec.seq hg (Exec.seq hj hw))))),?_,?_⟩
  · open Polynomial in
      simp only [initializationBudget,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat]
      have a := Nat.mul_le_mul_right (8*n+41) size
      have b := Nat.mul_le_mul_right (32*n+58) size'
      omega
  · constructor
    · exact (hj.frame 70 (by decide)).trans f70
    · exact (hj.frame 71 (by decide)).trans f8
    · exact (congrFun rj 8).trans u8
    · exact ((hj.frame 73 (by decide)).trans f70).trans empty_mask.symm
    · rw [initial_remaining]; exact (hj.frame 74 (by decide)).trans f8
    · exact ((hj.frame 75 (by decide)).trans f70).trans (initial_certs _).symm

end OptimalSorting.RepairStateMachine
