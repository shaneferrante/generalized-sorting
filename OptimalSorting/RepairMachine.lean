import OptimalSorting.RepairLoopMachine

namespace OptimalSorting.RepairMachine
open Model GeneralizedSorting Machine QueryRAM Polynomial
open DenseParametersMachine (I op lit entry)
open RepairStateMachine (low low_inj)
open RepairProcedures (packed)
open RepairEffects (envData optionData tick finishIter)
open RepairTape (observe)
open FillMachine (readDirection)
variable {n : ℕ} {G : Graph n}

def load : List (Op 76) := [.copy 30 70,.clear 31,.clear 32,.clear 33,.clear 34,.clear 35,.clear 36,.clear 37,.clear 38,
  .clear 39,.clear 40,.clear 41,.clear 42,.clear 43,.clear 44,.clear 45]
def args : List (Op 76) := [.clear 35,.pair 0 74 75,.pair 0 73 0,.pair 0 72 0,.pair 35 0 35,.copy 36 38,.pair 37 37 71,.pair 37 70 37]

namespace WithConfidence

def program (confidence : ℕ) : List I := [lit 4 1,lit 5 (confidence+3),op .add 6 0 4,op .clog 7 6 0,op .mul 7 5 7,op .mul 8 6 6,op .mul 8 8 6]
theorem parameters (confidence n : ℕ) : ParameterProgram.run (entry n 0) (program confidence) 7=repairTrials n confidence ∧
    ParameterProgram.run (entry n 0) (program confidence) 8=repairFuel n := by
  constructor <;> simp (config := {decide := true}) only [program,ParameterProgram.run,ParameterProgram.Instruction.update,
    ParameterProgram.Instruction.output,op,lit,entry,StageArithmetic.Operator.value, ↓reduceIte,repairTrials,repairFuel]; ring

theorem program_cost (confidence : ℕ) (bound : confidence≤6) : ∃ C : Polynomial ℕ, ∀ n, ParameterProgram.cost (entry n 0) (program confidence)≤C.eval n := by
  obtain ⟨A,hA⟩ := ParameterProgram.cost_polynomial (r:=16) (program confidence).length
  refine ⟨A.comp (X+9),?_⟩; intro n; simp only [eval_comp,eval_add,eval_X,eval_ofNat]
  apply hA _ rfl
  · intro j; unfold entry; split_ifs <;> omega
  · simp [program,lit,op,ParameterProgram.Safe,ParameterProgram.Special]; omega

theorem trials_bound (confidence n : ℕ) (h : confidence≤6) : repairTrials n confidence≤9*(n+1) :=
  Nat.mul_le_mul (by omega : confidence+3≤9) ((Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (Nat.lt_two_pow_self.le))

def setup (confidence : ℕ) : Code 76 := .seq RepairStateMachine.initialCode (.seq (opsCode load) (.seq ((ParameterProgram.code (program confidence)).rename (low (by decide))) (opsCode args)))
def code (confidence : ℕ) : Block 76 := .seq (.base (.pure (setup confidence))) (RepairLoopMachine.code.rename (low (by decide)))

set_option maxRecDepth 12000 in
theorem setup_exec (confidence : ℕ) (bound : confidence≤6) : ∃ B : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (S : Finset (Arc n)) (t : Store 76) (_hn : t 70=Data.unary n)
    (_hF : t 69=DenseNodeMachine.edges (Repair.allEdges G)) (_hS : t 71=EdgeMatrixMachine.matrix S),
    let P := Repair.prediction (readDirection (G:=G) S)
    ∃ w c, Exec (setup confidence) t w c ∧ c≤B.eval n ∧ w 35=optionData packed (some (repairInitial P)) ∧
      w 36=Data.unary (repairFuel n) ∧ w 37=envData P (repairTrials n confidence) := by
  obtain ⟨A,hA⟩ := program_cost confidence bound
  refine ⟨RepairStateMachine.initializationBudget+A+53,?_⟩
  intro n G S t hn hF hS P
  obtain ⟨a,k,ha,hk,st⟩ := RepairStateMachine.initialize_exec S t hn hF hS
  let b := opsRun load a
  have hb : Exec (opsCode load) a b 33 := opsCode_exec ..
  have rep : ParameterProgram.Represents (b ∘ low (by decide)) (entry n 0) := by
    intro j; fin_cases j <;> simp [b,load,opsRun,Op.apply,low,Function.comp_apply,ParameterProgram.slot,entry,st.vertices,Data.unary]
  obtain ⟨u,c,hu,hc,ou⟩ := ParameterProgram.code_exec (program confidence) _ _ rep
  obtain ⟨d,hd,r⟩ := hu.rename _ (low_inj _) b rfl
  have high : ∀ j : Fin 76, 70≤j.val → j∉(opsCode load).writes := by decide
  have keep (j : Fin 76) (hj : 70≤j.val) := (hd.frame j (castLE_not_mem_writes (by decide) _ _ (by omega))).trans (hb.frame j (high _ hj))
  have read (j : Fin 16) := (congrFun r (ParameterProgram.slot j)).trans (ou j)
  have d37 : d 37=Data.unary (repairTrials n confidence) := (read 7).trans (congrArg Data.unary (parameters confidence n).1)
  have d38 : d 38=Data.unary (repairFuel n) := (read 8).trans (congrArg Data.unary (parameters confidence n).2)
  let w := opsRun args d
  have hw : Exec (opsCode args) d w 17 := opsCode_exec ..
  refine ⟨w,_,Exec.seq ha (Exec.seq hb (Exec.seq hd hw)),by have := hA n; simp only [eval_add,eval_ofNat]; omega,?_,?_,?_⟩
  · simp only [w,args,opsRun,Op.apply]; simp [optionData,packed,keep 72 (by decide),keep 73 (by decide),keep 74 (by decide),keep 75 (by decide),
      st.known,st.processed,st.remaining,st.certificates,P]
  · exact d38
  · simp [w,args,opsRun,Op.apply,envData,d37,keep 70 (by decide),keep 71 (by decide),st.vertices,st.prediction,P]

theorem code_exec (confidence : ℕ) (bound : confidence≤6) : ∃ B : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (S : Finset (Arc n)) (h : Hidden G) (bits : ℕ → Bool) (i q : ℕ)
    (s : Store 76) (_hn : s 70=Data.unary n) (_hF : s 69=DenseNodeMachine.edges (Repair.allEdges G)) (_hS : s 71=EdgeMatrixMachine.matrix S),
    let P := Repair.prediction (readDirection (G:=G) S)
    let z := observe h bits (repairLoop P (repairTrials n confidence) (repairFuel n) (repairInitial P)) i
    ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 (code confidence) s i q t z.nextBit (q+z.queries) c ∧
      c≤B.eval n ∧ t 0=optionData packed z.value := by
  obtain ⟨A,hA⟩ := setup_exec confidence bound
  refine ⟨A+(X+1)^3*(tick.budget.polynomial+9)+finishIter.budget.polynomial+5,?_⟩
  intro n G S h bits i q s hn hF hS P z
  obtain ⟨b,k,hb,hk,b35,b36,b37⟩ := hA S s hn hF hS
  obtain ⟨u,c,hu,hc,u0⟩ := RepairLoopMachine.repair_exec P _ _ (trials_bound confidence n bound) h bits i q (b ∘ low (by decide)) b35 b36 b37
  obtain ⟨t,ht,r⟩ := hu.rename _ (low_inj _) b rfl
  refine ⟨t,_,BlockExec.seq (.base (.pure hb _)) ht,?_,(congrFun r 0).trans u0⟩
  simp only [eval_add,eval_pow,eval_mul,eval_X,eval_one,eval_ofNat,RepairProcedures.Budget.eval_polynomial]
  unfold repairFuel at hc; omega

end WithConfidence

abbrev program := WithConfidence.program 6
abbrev setup := WithConfidence.setup 6
abbrev code := WithConfidence.code 6

theorem parameters (n : ℕ) : ParameterProgram.run (entry n 0) program 7=repairTrials n 6 ∧
    ParameterProgram.run (entry n 0) program 8=repairFuel n :=
  WithConfidence.parameters 6 n

theorem program_cost : ∃ C : Polynomial ℕ, ∀ n, ParameterProgram.cost (entry n 0) program≤C.eval n :=
  WithConfidence.program_cost 6 (by decide)

theorem trials_bound (n : ℕ) : repairTrials n 6≤9*(n+1) :=
  WithConfidence.trials_bound 6 n (by decide)

theorem setup_exec : ∃ B : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (S : Finset (Arc n)) (t : Store 76) (_hn : t 70=Data.unary n)
    (_hF : t 69=DenseNodeMachine.edges (Repair.allEdges G)) (_hS : t 71=EdgeMatrixMachine.matrix S),
    let P := Repair.prediction (readDirection (G:=G) S)
    ∃ w c, Exec setup t w c ∧ c≤B.eval n ∧ w 35=optionData packed (some (repairInitial P)) ∧
      w 36=Data.unary (repairFuel n) ∧ w 37=envData P (repairTrials n 6) :=
  WithConfidence.setup_exec 6 (by decide)

theorem code_exec : ∃ B : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (S : Finset (Arc n)) (h : Hidden G) (bits : ℕ → Bool) (i q : ℕ)
    (s : Store 76) (_hn : s 70=Data.unary n) (_hF : s 69=DenseNodeMachine.edges (Repair.allEdges G)) (_hS : s 71=EdgeMatrixMachine.matrix S),
    let P := Repair.prediction (readDirection (G:=G) S)
    let z := observe h bits (repairLoop P (repairTrials n 6) (repairFuel n) (repairInitial P)) i
    ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 code s i q t z.nextBit (q+z.queries) c ∧
      c≤B.eval n ∧ t 0=optionData packed z.value :=
  WithConfidence.code_exec 6 (by decide)

end OptimalSorting.RepairMachine
