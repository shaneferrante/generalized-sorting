import OptimalSorting.RecoveryTrace

namespace OptimalSorting.SorterMachine
open Model Incidences GeneralizedSorting Machine QueryRAM Polynomial
open FillMachine (readDirection)
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤106) : Fin r → Fin 106 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤106) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 106 => j.val) e)

def above {r : ℕ} (b : Block r) (hr : r≤106) (j : Fin 106) (hj : r≤j.val) : j∉(b.rename (low hr)).writes := by
  rw [Block.rename_writes]; intro he; obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp he; exact Nat.not_le_of_gt v.isLt hj

def queryRegs (v : Fin 26) : Fin 106 := low (by decide) (FillMachine.regs v)
theorem query_injective : Function.Injective queryRegs := (low_inj _).comp FillMachine.regs_inj

def publicEdges (G : Graph n) := QueryListMachine.inputList G.edges.attach
def vertices (xs : List (Vertex n)) := Data.list (xs.map fun v => Data.unary v.val)
def full_list (G : Graph n) : publicEdges G=DenseNodeMachine.edges (Repair.allEdges G) := by
  rw [DenseNodeMachine.edges_eq]; simp [publicEdges,edgeList,Repair.mem_all]
def size (G : Graph n) : G.edges.length≤n^2 := by
  simpa [Repair.allEdges,List.toFinset_card_of_nodup G.nodup.attach] using Partial.edge_count (Repair.allEdges G)

structure Inputs (G : Graph n) (s : Store 106) : Prop where
  size : s 104=Data.unary n
  edges : s 105=publicEdges G

def rescue : Block 106 := .seq (.base (.pure (opsCode [.copy 23 104,.copy 24 105]))) (QueryListMachine.queryOrderBlock.rename queryRegs)
def knownOrder : Code 106 := .seq (opsCode [.left 8 0,.left 8 8,.copy 23 104]) (QueryListMachine.orderCode.rename (low (by decide)))
def closeRepair : Block 106 := .branch 0 rescue (.base (.pure knownOrder))
def prepRepair : List (Op 106) := [.copy 69 105,.copy 70 104,.copy 71 78]
def recovery : Block 106 := .seq (.base (.pure (opsCode prepRepair))) (.seq (RepairMachine.code.rename (low (by decide))) closeRepair)
def predict : Block 106 := .seq (CompletePredictorMachine.code.rename (low (by decide))) (.branch 2 rescue recovery)
def beginOps : List (Op 106) := [.right 3 104,.copy 76 104,.copy 77 105,.copy 79 104,.clear 0]
def setup : Code 106 := .seq (opsCode beginOps) (unaryPushCode 79 0 32)
def code : Block 106 := .seq (.base (.pure setup)) (.branch 3 rescue predict)

noncomputable def rescueBound : Polynomial ℕ := (4*X+7)+(X^2*(34*X+63+17)+1)+((4*X+9)+X*(12*X*X+38*X+46)+16)+8

theorem rescue_exec (h : Hidden G) (bits : ℕ → Bool) (i q : ℕ) (s : Store 106) (hs : Inputs G s) :
    ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 rescue s i q t i (q+G.edges.length) c ∧
      c≤rescueBound.eval n ∧ t 15=vertices h.order := by
  let ops : List (Op 106) := [.copy 23 104,.copy 24 105]
  let a := opsRun ops s
  have ha : Exec (opsCode ops) s a 5 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,u15⟩ := QueryListMachine.query_order_exec h G.edges.attach (a ∘ queryRegs) (by exact hs.size) (by exact hs.edges) (SamplerWork.coinTape bits) i q
  obtain ⟨t,ht,r⟩ := hu.rename _ query_injective a rfl
  have order := congrArg Run.value (fallback_exact G h bits i)
  simp only [fallback,run_queryList,Finset.empty_union] at order
  rw [order] at u15; simp only [List.length_attach] at hc ht
  refine ⟨t,_,BlockExec.seq (.base (.pure ha i)) ht,?_,(congrFun r 15).trans u15⟩
  have hm := size G
  simp only [rescueBound,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one]
  unfold QueryListMachine.budget allQueryBudget knowledgeQueryBudget at hc
  have := Nat.mul_le_mul_right (34*n+63+17) hm; omega

noncomputable def orderBound : Polynomial ℕ := (4*X+9)+X*(12*X*X+38*X+46)+24
theorem order_exec (s : RepairState n) (t : Store 106) (ht : t 0=RepairEffects.optionData RepairProcedures.packed (some s)) (hn : t 104=Data.unary n) :
    ∃ w c, Exec knownOrder t w c ∧ c≤orderBound.eval n ∧ w 15=vertices (topSort s.known Finset.univ n) := by
  let ops : List (Op 106) := [.left 8 0,.left 8 8,.copy 23 104]
  let a := opsRun ops t
  have ha : Exec (opsCode ops) t a 7 := opsCode_exec ..
  obtain ⟨u,c,hu,h15,hc⟩ := QueryListMachine.order_code s.known (a ∘ low (r:=26) (by decide))
    (by exact hn) (by simp [a,ops,low,opsRun,Op.apply,ht,RepairEffects.optionData,RepairProcedures.packed,Data.left,EdgeMatrixMachine.matrix])
  obtain ⟨w,hw,r⟩ := hu.rename _ (low_inj _) a rfl
  exact ⟨w,_,Exec.seq ha hw,by simp only [orderBound,eval_add,eval_mul,eval_X,eval_ofNat]; omega,(congrFun r 15).trans h15⟩

theorem recovery_exec : ∃ B : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (S : Finset (Arc n)) (h : Hidden G) (bits : ℕ → Bool)
    (cap i q : ℕ) (_hp : 0<cap) (s : Store 106) (_hs : Inputs G s) (_mat : s 78=EdgeMatrixMachine.matrix S),
    let z := Model.run h bits (FairCompiler.compile (fallback G) (Repair.recover (readDirection S)) cap) i
    ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 recovery
      s i q t (i+z.bits) (q+z.queries) c ∧ c≤B.eval n ∧ t 15=vertices h.order := by
  obtain ⟨A,hA⟩ := RepairMachine.code_exec
  refine ⟨A+orderBound+rescueBound+12,?_⟩
  intro n G S h bits cap i q hp s hs mat
  rw [RecoveryTrace.recover_run h _ bits cap i hp]
  let a := opsRun prepRepair s
  have ha : Exec (opsCode prepRepair) s a 7 := opsCode_exec ..
  let z := RecoveryTrace.path h (readDirection S) bits i
  have hi := RecoveryTrace.path_next h (readDirection S) bits i
  change i≤z.nextBit at hi
  obtain ⟨u,k,hu,hk,u0⟩ := hA S h bits i q (a ∘ low (r:=76) (by decide)) (by exact hs.size) (by exact hs.edges.trans (full_list G)) (by exact mat)
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) a rfl
  have b0 : b 0=RepairEffects.optionData RepairProcedures.packed z.value := (congrFun r 0).trans u0
  have bs : Inputs G b := ⟨(hb.frame 104 (above _ _ _ (by decide))).trans hs.size,(hb.frame 105 (above _ _ _ (by decide))).trans hs.edges⟩
  change ∃ t c, BlockExec _ _ _ _ _ _ _ _ _ _ t (i+(z.nextBit-i)) (q+(z.queries+_)) c ∧ _ ∧ _
  rw [show i+(z.nextBit-i)=z.nextBit by omega]
  cases hz : z.value with
  | none =>
    rw [hz] at b0; simp only [Option.isSome_none,Bool.false_eq_true,if_false] 
    obtain ⟨t,l,ht,hl,t15⟩ := rescue_exec h bits z.nextBit (q+z.queries) b bs
    have run := BlockExec.seq (.base (.pure ha i)) (BlockExec.seq hb (BlockExec.branch_nil (b:=.base (.pure knownOrder)) b0 ht))
    exact ⟨t,_,(Nat.add_assoc ..) ▸ run,by simp only [eval_add,eval_ofNat]; omega,t15⟩
  | some state =>
    rw [hz] at b0; simp only [Option.isSome_some,if_true,Nat.add_zero]
    obtain ⟨t,l,ht,hl,t15⟩ := order_exec state b b0 bs.size
    have run := BlockExec.seq (.base (.pure ha i)) (BlockExec.seq hb (BlockExec.branch_pair (a:=rescue) b0 (.base (.pure ht _))))
    exact ⟨t,_,run,by simp only [eval_add,eval_ofNat]; omega,t15.trans (congrArg vertices (RecoveryTrace.successful h _ bits i state hz).2)⟩

end OptimalSorting.SorterMachine
