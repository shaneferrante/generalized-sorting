import OptimalSorting.HighProbabilityRepairRAM
import OptimalSorting.HighProbabilityPrediction

/-! Capped repair from a physical list of input edges and its direction matrix.
The caller supplies the public mistake allowance. Register 2 reports success
and register 15 contains the certified order on success. -/
namespace OptimalSorting.HighProbability.RepairAttemptMachine
open Model GeneralizedSorting Machine QueryRAM Polynomial SorterMachine
open DenseParametersMachine (I op lit entry)
open RepairRAM (path)
open FillMachine (readDirection)
variable {n : ℕ} {G : Graph n}

def program : List I := [lit 4 1,lit 5 9,op .add 6 0 4,op .clog 6 6 0,op .mul 6 5 6,
  op .mul 6 0 6,op .add 7 0 1,op .add 7 7 6,op .add 7 7 7]

private theorem formula (n a : ℕ) : ParameterProgram.run (entry n a) program 7=repairCap n 3 a := by
  simp (config := {decide := true}) only [program,ParameterProgram.run,ParameterProgram.Instruction.update,
    ParameterProgram.Instruction.output,op,lit,entry,StageArithmetic.Operator.value, ↓reduceIte,
    repairRecordThreshold,repairCap]; ring

def load : List (Op 106) := [.copy 30 104,.copy 31 103,.clear 32,.clear 33,.clear 34,.clear 35,
  .clear 36,.clear 37,.clear 38,.clear 39,.clear 40,.clear 41,.clear 42,.clear 43,.clear 44,.clear 45]
def install : List (Op 106) := [.copy 76 37,.clear 77,.pair 77 77 77,.copy 69 105,.copy 70 104,.copy 71 78]
def setup : Code 106 := .seq (opsCode load) (.seq ((ParameterProgram.code program).rename (low (by decide))) (opsCode install))

private theorem prepare (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n}
    (S : Finset (Arc n)) (a : ℕ) (s : Store 106), SorterMachine.Inputs G s →
    s 78=EdgeMatrixMachine.matrix S → s 103=Data.unary a → a≤caps.eval n →
    ∃ b d, Exec setup s b d ∧ d≤P.eval n ∧ b 70=Data.unary n ∧ b 69=DenseNodeMachine.edges (Repair.allEdges G) ∧
      b 71=EdgeMatrixMachine.matrix S ∧ b 76=Data.unary (repairCap n 3 a) ∧ b 77=Data.bit true ∧ b 104=Data.unary n := by
  obtain ⟨P,hP⟩ := ParameterProgram.cost_polynomial (r:=16) program.length
  let U := X+caps+9
  refine ⟨P.comp U+50,?_⟩
  intro n G S a s hs hS allowance ha
  have cost := hP program rfl (entry n a) (U.eval n) (by
    intro j; simp [entry,U]; split_ifs <;> omega) (by simp [program,lit,op,U,ParameterProgram.Safe,ParameterProgram.Special])
  let f := opsRun load s
  have hf : Exec (opsCode load) s f 33 := opsCode_exec ..
  have rep : ParameterProgram.Represents (f ∘ low (by decide)) (entry n a) := by
    intro j; fin_cases j <;> simp [ParameterProgram.slot,entry,low,Function.comp_apply,f,load,opsRun,Op.apply,
      hs.size,allowance,Data.unary]
  obtain ⟨u,c,hu,hc,res⟩ := ParameterProgram.code_exec program _ _ rep
  obtain ⟨z,hz,r⟩ := hu.rename _ (low_inj _) f rfl
  have keep (j : Fin 106) (hj : 78≤j.val) : z j=s j := by
    have free : j∉((ParameterProgram.code program).rename (low (by decide))).writes := by
      rw [Code.rename_writes]; rintro mem; obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp mem
      exact (Nat.not_le_of_gt v.isLt) (by change 78≤v.val at hj; omega)
    exact (hz.frame j free).trans (hf.frame j ((by decide : ∀ j : Fin 106, 78≤j.val → j∉(opsCode load).writes) _ hj))
  let b := opsRun install z
  have hb : Exec (opsCode install) z b 13 := opsCode_exec ..
  have B : z 37=Data.unary (repairCap n 3 a) := (congrFun r (ParameterProgram.slot 7)).trans ((res _).trans (congrArg Data.unary (formula ..)))
  refine ⟨b,_,.seq hf (.seq hz hb),?_,(keep 104 (by decide)).trans hs.size,
    (keep 105 (by decide)).trans (hs.edges.trans (full_list G)),(keep 78 (by decide)).trans hS,B,rfl,(keep 104 (by decide)).trans hs.size⟩
  simp only [eval_add,eval_ofNat,eval_comp]; omega

private def fail : Block 106 := .base (.pure (.op (.clear 2)))
private def accept : Block 106 := .base (.pure (.seq knownOrder (opsCode [.clear 2,.pair 2 2 2])))
def code : Block 106 := .seq (.base (.pure setup)) (.seq (RepairRAM.repairBlock.rename (low (by decide)))
  (.branch 77 fail (.branch 0 fail accept)))

theorem repair_exec (caps : Polynomial ℕ) : ∃ F : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n}
    (S : Finset (Arc n)) (h : Hidden G) (bits : ℕ → Bool) (a i q : ℕ) (s : Store 106),
    SorterMachine.Inputs G s → s 78=EdgeMatrixMachine.matrix S → s 103=Data.unary a → a≤caps.eval n →
    let pred := readDirection (G:=G) S
    let v := RepairTape.observe h bits (repairAttempt pred 3 a) i
    ∃ out j d, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits)
      0 1 13 code s i q out j (q+v.queries) d ∧ d≤F.eval n ∧
      out 2=Data.bit v.value.isSome ∧ (v.value.isSome → out 15=vertices h.order ∧ j=v.nextBit) ∧
      i≤j ∧ j≤(path h pred bits i).nextBit := by
  obtain ⟨A,init⟩ := prepare caps
  obtain ⟨F,repair⟩ := RepairRAM.guarded_exec
  refine ⟨A+F+orderBound+12,?_⟩
  intro n G S h bits a i q s hs mat h103 ha pred v
  obtain ⟨b,l,hb,hl,b70,b69,b71,b76,b77,b104⟩ := init S a s hs mat h103 ha
  obtain ⟨f,j,d,hf,hd,ret⟩ := repair S h bits i q a (b ∘ low (by decide)) b70 b69 b71 b76 b77
  obtain ⟨z,eh,rep⟩ := hf.rename _ (low_inj _) b rfl
  let full := path h pred bits i
  have first : i≤full.nextBit := RepairTape.next_ge .. 
  have law := RepairRAM.capped_result h pred bits i a
  have flag := congrArg Option.isSome law.2.1
  simp only [Option.isSome_map] at flag
  have finishNil {k : ℕ} (bit : v.value.isSome=false) (bad :
      BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits)
        0 1 13 (.branch 77 fail (.branch 0 fail accept)) z j (q+v.queries) ((Op.clear (2:Fin 106)).apply z) j (q+v.queries) k)
      (hk : k≤3) (lo : i≤j) (hi : j≤full.nextBit) :
      ∃ out j d, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits)
        0 1 13 code s i q out j (q+v.queries) d ∧ d≤(A+F+orderBound+12).eval n ∧
        out 2=Data.bit v.value.isSome ∧ (v.value.isSome → out 15=vertices h.order ∧ j=v.nextBit) ∧ i≤j ∧ j≤full.nextBit := by
    refine ⟨_,j,_,.seq (.base (.pure hb i)) (.seq eh bad),?_,?_,?_,lo,hi⟩
    · simp only [eval_add,eval_ofNat]; omega
    · simp [Op.apply,bit,Data.bit]
    · simp [bit]
  by_cases yes : full.queries≤repairCap n 3 a
  · rw [if_pos yes] at ret flag
    have ok : z 77=.pair .nil .nil := (congrFun rep 77).trans ret.2.1
    have stop : j=full.nextBit := ret.1.trans (law.2.2 yes)
    have state : z 0=RepairEffects.optionData RepairProcedures.packed full.value := (congrFun rep 0).trans ret.2.2
    cases success : full.value with
    | none =>
      have vanished : z 0=.nil := by simpa [success,RepairEffects.optionData] using state
      have bit : v.value.isSome=false := by simpa [show (path h pred bits i).value=none from success] using flag
      exact finishNil bit (.branch_pair ok (.branch_nil vanished (.base (.pure (.op _ z) j)))) (by decide) (stop ▸ first) stop.le
    | some st =>
      have bit : v.value.isSome=true := by simpa [show (path h pred bits i).value=some st from success] using flag
      have st0 : z 0=RepairEffects.optionData RepairProcedures.packed (some st) := success ▸ state
      have z104 : z 104=Data.unary n := (eh.frame _ (above _ _ _ (by decide))).trans b104
      obtain ⟨w,c,hw,hc,w15⟩ := order_exec st z st0 z104
      let out := opsRun [.clear (2:Fin 106),.pair 2 2 2] w
      have ho : Exec (opsCode [.clear (2:Fin 106),.pair 2 2 2]) w out 5 := opsCode_exec ..
      have sorted := (RepairRAM.success_order h pred bits i st success).2
      refine ⟨out,j,_,.seq (.base (.pure hb i)) (.seq eh (.branch_pair ok
        (.branch_pair st0 (.base (.pure (.seq hw ho) j))))),?_,?_,fun _ => ⟨w15.trans (congrArg vertices sorted),ret.1⟩,stop ▸ first,stop.le⟩
      · simp only [eval_add,eval_ofNat]; omega
      · rw [bit]; rfl
  · rw [if_neg yes] at ret flag
    have bit : v.value.isSome=false := flag
    exact finishNil bit (.branch_nil ((congrFun rep 77).trans ret.1) (.base (.pure (.op _ z) j))) (by decide) ret.2.1 ret.2.2

/-- The repair block with the complete predictor's proved mistake allowance.
Run it on any direction matrix, including a falsely accepted one. -/
theorem repair_words (H : Polynomial ℕ) : ∃ F T : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n}
    (S : Finset (Arc n)) (h : Hidden G) (bits : ℕ → Bool) (i q : ℕ) (s : Store 106) (heap : HeapState 106),
    let a := predictionErrorFactor*n*Phases.L n
    SorterMachine.Inputs G s → s 78=EdgeMatrixMachine.matrix S → s 103=Data.unary a →
    StoreRep heap s → heap.heap.Bounded → heap.heap.length≤H.eval n →
    let v := RepairTape.observe h bits (repairAttempt (readDirection S) 3 a) i
    let z := code.wordResult (Repair.graph G) 0 1 13 heap (F.eval n) (fun e => e.answer (Repair.hidden h))
      (SamplerWork.coinTape bits) i q
    z.value.pc.val=code.codeSize ∧ z.queries=q+v.queries ∧
      z.value.state.readData 1 (z.value.state.regs 2)=Data.bit v.value.isSome ∧
      (v.value.isSome → z.value.state.readData (n*(n+1)) (z.value.state.regs 15)=vertices h.order ∧ z.nextBit=v.nextBit) ∧
      RAM.weightedInstructionBudget (RAM.wordWidth (code.compilationBound heap (F.eval n))) (8*F.eval n)≤T.eval n := by
  let caps := C predictionErrorFactor*X*(X+2)
  obtain ⟨F,hF⟩ := repair_exec caps
  refine ⟨F,8*F*(H+8*F+C (code.codeSize+110)),?_⟩
  intro n G S h bits i q s heap a hs h78 h103 rep bounded hh v z
  have enough : a≤caps.eval n := by
    simp only [caps,eval_mul,eval_add,eval_X,eval_C,eval_ofNat]
    exact Nat.mul_le_mul_left _ (DrawWork.L_upper n)
  obtain ⟨out,j,d,he,hd,h2,returned,_,_⟩ := hF S h bits a i q s hs h78 h103 enough
  obtain ⟨pc,hi,hq,w,hw,hr⟩ := he.compile_words (by decide) heap rep bounded _ hd
  have small (b : Bool) : (Data.bit b).nodes≤1 := by cases b <;> decide
  refine ⟨pc,hq,(representedWord_readData w out _ hw hr 2 1 (h2 ▸ small _)).trans h2,?_,?_⟩
  · intro good
    obtain ⟨ans,cursor⟩ := returned good
    have len : (vertices h.order).nodes≤n*(n+1) := by
      unfold vertices
      exact (list_nodes_bound _ _ n (fun v _ => by rw [Data.unary_nodes]; exact v.isLt.le)).trans_eq
        (by rw [Repair.order_length])
    exact ⟨(representedWord_readData w out _ hw hr 15 _ (ans ▸ len)).trans ans,hi.trans cursor⟩
  · have width : RAM.wordWidth (code.compilationBound heap (F.eval n))+1≤heap.heap.length+8*F.eval n+(code.codeSize+110) := by
      have hl := Nat.log2_le_self (code.compilationBound heap (F.eval n)); unfold RAM.wordWidth
      dsimp only [Block.compilationBound] at hl ⊢; omega
    simp only [eval_add,eval_mul,eval_C,eval_ofNat]; exact Nat.mul_le_mul_left _ (width.trans (by gcongr))

end OptimalSorting.HighProbability.RepairAttemptMachine
