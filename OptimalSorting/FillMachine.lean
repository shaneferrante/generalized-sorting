import OptimalSorting.ScheduledPredictorMachine

namespace OptimalSorting.FillMachine
open Model Incidences Finset GeneralizedSorting Machine QueryRAM
open EdgeMatrixMachine (matrix)
open DenseNodeMachine (edges)
open PredictionMatrixScan (physical)
open CallTrace Polynomial
variable {n : ℕ} {G : Graph n}

def readDirection (R : Finset (Arc n)) (e : Edge G) := decide (e.val∈R)
def filled (h : Hidden G) (F : Finset (Edge G)) (S : Finset (Arc n)) := (S \ physical F) ∪ trueArcs h (edgeList F)

theorem fill_trace (h : Hidden G) (pred : Edge G → Bool) (es : List (Edge G)) (bits : ℕ → Bool) (cap i : ℕ) :
    Traces (Schedule.fill pred es) h bits cap i
      ⟨some (fun e => if e∈es then h.answer e else pred e),es.length,cap,i⟩ := by
  induction es with
  | nil => intro β rescue k; simpa [Schedule.fill,CallTrace.pure] using traces_pure pred h bits cap i rescue k
  | cons e es ih =>
    let f := fun (g : Edge G → Bool) x => if x=e then h.answer e else g x
    have step := @Traces.map _ _ _ _ _ _ _ _ _ _ ih f
    have id : f (fun x => if x∈es then h.answer x else pred x) =
        fun x => if x∈e::es then h.answer x else pred x := by
      funext x; by_cases he : x=e <;> simp [f,he]
    intro β rescue k
    simp only [Schedule.fill,FiniteProgram.bind,FairCompiler.compile,Model.run]
    rw [step rescue k]
    simp only [Result.resume,Result.map,Option.map_some,id,Option.elim_some,List.length_cons]
    congr 1; omega

theorem filled_trace (h : Hidden G) (F : Finset (Edge G)) (S : Finset (Arc n)) (bits : ℕ → Bool) (cap i : ℕ) :
    Traces (Schedule.fill (readDirection S) (edgeList F)) h bits cap i
      ⟨some (readDirection (G:=G) (filled h F S)),F.card,cap,i⟩ := by
  have id : (fun e : Edge G => if e∈edgeList F then h.answer e else readDirection S e) = readDirection (filled h F S) := by
    funext e
    have hf : e∈edgeList F ↔ e∈F := by rw [← List.mem_toFinset,edgeList_set]
    simp only [hf,readDirection,filled,mem_union,mem_sdiff,PredictionMatrixScan.mem_physical,trueArcs,PredictionMergeMachine.direction_member]
    by_cases he : e∈F <;> simp [he]
  intro β rescue k
  simpa only [id,edgeList_length] using fill_trace h (readDirection S) (edgeList F) bits cap i rescue k

def regs (v : Fin 26) : Fin 76 := Fin.castLE (by decide) ((Equiv.swap 0 20) ((Equiv.swap 1 21) ((Equiv.swap 13 22) v)))
theorem regs_inj : Function.Injective regs := by decide
def load : List (Op 76) := [.copy 8 51,.copy 24 66]
def code : Block 76 := .seq (.base (.pure PredictionMergeMachine.first)) (.seq (.base (.pure (opsCode load))) (allQueryBlock.rename regs))
def budget (n m : ℕ) := PredictionMergeMachine.buildBudget n m+PredictionMergeMachine.combineBudget n+allQueryBudget n m+8

theorem cost_poly : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (F : Finset (Edge G)), budget n F.card≤P.eval n := by
  refine ⟨4*X+15+X^2*(32*X+58)+(X*(X*(16*X+66+8)+12)+11+8)+(X^2*(34*X+63+17)+1)+8,?_⟩
  intro n G F; have hm := Partial.edge_count F
  simp only [budget,PredictionMergeMachine.buildBudget,PredictionMergeMachine.combineBudget,allQueryBudget,knowledgeQueryBudget,
    matrixScanBudget,eval_add,eval_mul,eval_X,eval_pow,eval_ofNat,eval_one]
  gcongr

set_option maxRecDepth 12000 in
theorem code_exec (h : Hidden G) (F : Finset (Edge G)) (S : Finset (Arc n)) (bits : ℕ → Bool) (i asks : ℕ)
    (s : Store 76) (hn : s 64=Data.unary n) (hs : s 65=matrix S) (hf : s 66=edges F) :
    ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 code
      s i asks t i (asks+F.card) c ∧ c≤budget n F.card ∧ t 8=matrix (filled h F S) := by
  let ps := (edgeList F).map Subtype.val
  obtain ⟨a,k,ha,hk,a8⟩ := PredictionMergeMachine.build_exec 66 (by decide) ps s hn hf
  rw [PredictionMatrixScan.physical_list] at a8
  obtain ⟨b,l,hb,hl,b51⟩ := PredictionMergeMachine.combine_exec .diff 65 S (physical F) a ((ha.frame 64 (by decide)).trans hn)
    ((ha.frame 65 (by decide)).trans hs) a8
  have first : Exec PredictionMergeMachine.first s b _ := .seq ha hb
  let d := opsRun load b
  have hd : Exec (opsCode load) b d 5 := opsCode_exec ..
  obtain ⟨u,c,hu,u8,_,hc⟩ := allQueryBlock_exec (Repair.graph G) ((edgeList F).map QueryListMachine.device) (fun e => e.answer (Repair.hidden h))
    (S \ physical F) (d ∘ regs) (by exact b51) (by exact (first.frame 66 (by decide)).trans (hf.trans (DenseNodeMachine.edges_eq F))) (SamplerWork.coinTape bits) i asks
  obtain ⟨t,ht,r⟩ := hu.rename regs regs_inj d rfl
  rw [QueryListMachine.device_outcome] at u8
  simp only [ps,List.length_map,edgeList_length] at hk hc ht
  exact ⟨t,_,BlockExec.seq (.base (.pure first _)) (BlockExec.seq (.base (.pure hd _)) ht),by unfold budget; omega,(congrFun r 8).trans u8⟩

end OptimalSorting.FillMachine
