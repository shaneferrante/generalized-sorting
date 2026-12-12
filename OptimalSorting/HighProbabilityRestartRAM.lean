import OptimalSorting.HighProbabilityRepairLaw

/-! Outer machine loop for a capped sorting attempt. An ordinary failure
retries, sampler exhaustion enters all-edge recovery immediately, and a
certified order terminates the loop. -/
namespace OptimalSorting.HighProbability.RestartMachine
open Model GeneralizedSorting Machine QueryRAM Polynomial
variable {n : ℕ} {G : Graph n} {σ : Type}

inductive Decision where | retry | fallback | sorted deriving DecidableEq
structure Ticket (σ : Type) where
  decision : Decision
  state : σ
  nextBit : ℕ
  queries : ℕ

structure Summary where
  sorted : Bool
  nextBit : ℕ
  queries : ℕ

def rounds (step : σ → ℕ → Ticket σ) : ℕ → σ → ℕ → Summary
  | 0,_,i => ⟨false,i,0⟩
  | k+1,x,i =>
    let a := step x i
    match a.decision with
    | .retry => let z := rounds step k a.state a.nextBit
                {z with queries := a.queries+z.queries}
    | .fallback => ⟨false,a.nextBit,a.queries⟩
    | .sorted => ⟨true,a.nextBit,a.queries⟩

def old : Fin 106 → Fin 107 := Fin.castLE (by decide)
private theorem old_inj : Function.Injective old := fun _ _ eq => Fin.ext (congrArg (fun j : Fin 107 => j.val) eq)
private theorem fresh (p : Block 106) : (106:Fin 107)∉(p.rename old).writes := by
  rw [Block.rename_writes]; rintro mem
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp mem
  have v := congrArg Fin.val eq
  exact (Nat.ne_of_lt j.isLt) v

def setCounter : Block 107 := .branch 3 (.base (.pure (.op (.clear 106))))
  (.base (.pure (.op (.right 106 106))))
def loop (attempt : Block 106) : Block 107 := .loop 106 (.seq (attempt.rename old) setCounter)
def close : Block 107 := .branch 2 (SorterMachine.rescue.rename old) (.base (.pure .skip))
def start : List (Op 107) := [.copy 106 104,.clear 2]
def driver (attempt : Block 106) : Block 107 := .seq (.base (.pure (opsCode start))) (.seq (loop attempt) close)

/-- The two flags describe the certified success and retry decisions. The
fallback branch also handles exhaustion of the n available attempts. -/
def Implements (h : Hidden G) (bits : ℕ → Bool) (attempt : Block 106)
    (step : σ → ℕ → Ticket σ) (ready : σ → Store 106 → Prop) (price : ℕ) :=
  ∀ x i q (s : Store 106), SorterMachine.Inputs G s → ready x s →
    let a := step x i
    ∃ u d, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits)
      0 1 13 attempt s i q u a.nextBit (q+a.queries) d ∧ d≤price ∧ SorterMachine.Inputs G u ∧
      u 2 = Data.bit (decide (a.decision=.sorted)) ∧ u 3 = Data.bit (decide (a.decision=.retry)) ∧
      (a.decision=.sorted → u 15=SorterMachine.vertices h.order) ∧ (a.decision=.retry → ready a.state u)

private theorem low_unchanged (o : Op 107) (s : Store 107) (ho : o.destination=106) :
    o.apply s ∘ old = s ∘ old := by
  funext j
  exact (Exec.op o s).frame _ (by simp only [Code.writes,Finset.mem_singleton,ho]; exact (Nat.ne_of_lt j.isLt) ∘ congrArg Fin.val)

theorem loop_exec (h : Hidden G) (bits : ℕ → Bool) (attempt : Block 106)
    (step : σ → ℕ → Ticket σ) (ready : σ → Store 106 → Prop) (price : ℕ)
    (run : Implements h bits attempt step ready price) (k : ℕ) (x : σ) (s : Store 107) (i q : ℕ)
    (pub : SorterMachine.Inputs G (s ∘ old)) (input : ready x (s ∘ old))
    (count : s 106=Data.unary k) (flag : s 2=.nil) :
    let z := rounds step k x i
    ∃ out d, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits)
      0 1 13 (loop attempt) s i q out z.nextBit (q+z.queries) d ∧ d≤k*(price+4)+1 ∧
      SorterMachine.Inputs G (out ∘ old) ∧ out 2=Data.bit z.sorted ∧
      (z.sorted → out 15=SorterMachine.vertices h.order) := by
  induction k generalizing x s i q with
  | zero =>
    exact ⟨s,1,.loop_nil count,by simp,pub,flag,by simp [rounds]⟩
  | succ k ih =>
    let a := step x i
    have pos : s 106=.pair .nil (Data.unary k) := count
    obtain ⟨u,d,he,hd,up,flag2,flag3,ans,again⟩ := run x i q (s ∘ old) pub input
    obtain ⟨v,hv,rep⟩ := he.rename old old_inj s rfl
    have gas : v 106=.pair .nil (Data.unary k) := (hv.frame _ (fresh attempt)).trans pos
    have f2 : v 2=Data.bit (decide (a.decision=.sorted)) := (congrFun rep 2).trans flag2
    have f3 : v 3=Data.bit (decide (a.decision=.retry)) := (congrFun rep 3).trans flag3
    change u 2=Data.bit (decide (a.decision=.sorted)) at flag2
    cases decision : a.decision with
    | retry =>
      let w := (Op.right (106:Fin 107) 106).apply v
      have hw : Exec (.op (.right 106 106)) v w 1 := .op _ _
      have wr : w ∘ old = u := (low_unchanged _ _ rfl).trans rep
      have gas' : w 106=Data.unary k := by simp [w,Op.apply,gas,Data.right]
      have nil2 : w 2=.nil := (congrFun wr 2).trans (by simpa [decision,Data.bit] using flag2)
      have yes : v 3=.pair .nil .nil := by simpa [decision,Data.bit] using f3
      obtain ⟨out,c,ho,hc,op,oflag,answer⟩ := ih a.state w a.nextBit (q+a.queries) (wr ▸ up)
        (wr ▸ again decision) gas' nil2
      refine ⟨out,1+(1+d+(1+1))+c,?_,?_,op,?_,?_⟩
      · simpa only [rounds,show (step x i).decision=.retry from decision,Nat.add_assoc,a] using
          BlockExec.loop_pair pos (BlockExec.seq hv (BlockExec.branch_pair (a:=.base (.pure (.op (.clear 106)))) yes
            (.base (.pure hw _)))) ho
      · rw [Nat.succ_mul]; omega
      · simpa only [rounds,show (step x i).decision=.retry from decision,a] using oflag
      · simpa only [rounds,show (step x i).decision=.retry from decision,a] using answer
    | fallback | sorted =>
      all_goals
        let w := (Op.clear (106:Fin 107)).apply v
        have hw : Exec (.op (.clear 106)) v w 1 := .op _ _
        have wr : w ∘ old=u := (low_unchanged _ _ rfl).trans rep
        have no : v 3=.nil := by simpa [decision,Data.bit] using f3
        have body := BlockExec.seq hv (BlockExec.branch_nil (b:=.base (.pure (.op (.right 106 106)))) no (.base (.pure hw _)))
        have all := BlockExec.loop_pair pos body (BlockExec.loop_nil (body:=.seq (attempt.rename old) setCounter)
          (by rfl : w 106=.nil))
        refine ⟨w,1+(1+d+(1+1))+1,?_,?_,wr ▸ up,?_,?_⟩
        · simpa only [loop,rounds,show step x i=a from rfl,decision] using all
        · rw [Nat.succ_mul]; omega
        · exact (congrFun wr 2).trans (by simpa only [rounds,show step x i=a from rfl,decision,
            decide_false,decide_true] using flag2)
        · first | exact fun _ => (congrFun wr 15).trans (ans decision)
                | simp [rounds,show step x i=a from rfl,decision]

/-- Executing the restart loop includes all comparisons in discarded attempts
and, on exhaustion, exactly one traversal of the public edge list. -/
theorem driver_exec (h : Hidden G) (bits : ℕ → Bool) (attempt : Block 106)
    (step : σ → ℕ → Ticket σ) (ready : σ → Store 106 → Prop) (price : ℕ)
    (run : Implements h bits attempt step ready price) (x : σ) (s : Store 107) (i q : ℕ)
    (pub : SorterMachine.Inputs G (s ∘ old)) (input : ready x (opsRun start s ∘ old)) :
    let z := rounds step n x i
    ∃ out d, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits)
      0 1 13 (driver attempt) s i q out z.nextBit (q+z.queries+(if z.sorted then 0 else G.edges.length)) d ∧
      d≤n*(price+4)+SorterMachine.rescueBound.eval n+12 ∧ out 15=SorterMachine.vertices h.order := by
  let b := opsRun start s
  have hb : Exec (opsCode start) s b 5 := opsCode_exec ..
  have bp : SorterMachine.Inputs G (b ∘ old) := ⟨pub.size,pub.edges⟩
  let z := rounds step n x i
  obtain ⟨u,c,hu,hc,up,u2,answer⟩ := loop_exec h bits attempt step ready price run n x b i q bp input pub.size rfl
  cases good : z.sorted with
  | false =>
    have flag : u 2=.nil := by simpa [show (rounds step n x i).sorted=false from good,Data.bit] using u2
    obtain ⟨v,d,hv,hd,v15⟩ := SorterMachine.rescue_exec h bits z.nextBit (q+z.queries) (u ∘ old) up
    obtain ⟨w,after,read⟩ := hv.rename old old_inj u rfl
    have endRun := BlockExec.branch_nil (b:=.base (.pure .skip)) flag after
    exact ⟨w,_,by simpa only [driver,close,show (rounds step n x i).sorted=false from good,Bool.false_eq_true,if_false]
      using BlockExec.seq (.base (.pure hb i)) (.seq hu endRun),by omega,(congrFun read 15).trans v15⟩
  | true =>
    have flag : u 2=.pair .nil .nil := by simpa [show (rounds step n x i).sorted=true from good,Data.bit] using u2
    have endRun := BlockExec.branch_pair (a:=SorterMachine.rescue.rename old) flag
      (BlockExec.base (RandomRAM.BlockExec.pure (Exec.skip u) z.nextBit) (queries:=q+z.queries)
        (G:=Repair.graph G) (oracle:=fun e => e.answer (Repair.hidden h)) (tape:=SamplerWork.coinTape bits)
        (c:=(0:Fin 107)) (x:=1) (y:=13))
    exact ⟨u,_,by simpa only [driver,close,show (rounds step n x i).sorted=true from good,if_true,Nat.add_zero]
      using BlockExec.seq (.base (.pure hb i)) (.seq hu endRun),by omega,answer good⟩

/-- Uniform polynomial overhead for the actual bounded-word outer controller
given a single polynomial-time attempt. -/
theorem driver_words (attempt : Block 106) (A H : Polynomial ℕ) : ∃ F T : Polynomial ℕ,
    ∀ {n : ℕ} {G : Graph n} (h : Hidden G) (bits : ℕ → Bool) {σ : Type}
      (step : σ → ℕ → Ticket σ) (ready : σ → Store 106 → Prop) (x : σ)
      (s : Store 107) (heap : HeapState 107) (i q : ℕ),
    Implements h bits attempt step ready (A.eval n) → SorterMachine.Inputs G (s ∘ old) →
    ready x (opsRun start s ∘ old) → StoreRep heap s → heap.heap.Bounded → heap.heap.length≤H.eval n →
    let z := rounds step n x i
    let words := (driver attempt).wordResult (Repair.graph G) 0 1 13 heap (F.eval n)
      (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) i q
    words.value.pc.val=(driver attempt).codeSize ∧ words.nextBit=z.nextBit ∧
      words.queries=q+z.queries+(if z.sorted then 0 else G.edges.length) ∧
      words.value.state.readData (n*(n+1)) (words.value.state.regs 15)=SorterMachine.vertices h.order ∧
      RAM.weightedInstructionBudget (RAM.wordWidth ((driver attempt).compilationBound heap (F.eval n))) (8*F.eval n)≤T.eval n := by
  let F := X*(A+4)+SorterMachine.rescueBound+12
  refine ⟨F,8*F*(H+8*F+C ((driver attempt).codeSize+111)),?_⟩
  intro n G h bits σ step ready x s heap i q run pub input rep bounded hh z result
  obtain ⟨out,d,exec,price,answer⟩ := driver_exec h bits attempt step ready _ run x s i q pub input
  have enough : d≤F.eval n := by simpa only [F,eval_add,eval_mul,eval_X,eval_ofNat] using price
  obtain ⟨pc,cursor,queries,u,ur,us⟩ := exec.compile_words (by decide) heap rep bounded _ enough
  have len : (SorterMachine.vertices h.order).nodes≤n*(n+1) := by
    unfold SorterMachine.vertices
    exact (list_nodes_bound _ _ n (fun v _ => by rw [Data.unary_nodes]; exact v.isLt.le)).trans_eq
      (by rw [Repair.order_length])
  refine ⟨pc,cursor,queries,(representedWord_readData u out _ ur us 15 _ (answer ▸ len)).trans answer,?_⟩
  have width : RAM.wordWidth ((driver attempt).compilationBound heap (F.eval n))+1≤
      heap.heap.length+8*F.eval n+((driver attempt).codeSize+111) := by
    have bound := Nat.log2_le_self ((driver attempt).compilationBound heap (F.eval n)); unfold RAM.wordWidth
    dsimp only [Block.compilationBound] at bound ⊢; omega
  simp only [eval_mul,eval_add,eval_ofNat,eval_C]; exact Nat.mul_le_mul_left _ (width.trans (by gcongr))

end OptimalSorting.HighProbability.RestartMachine
