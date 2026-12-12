import OptimalSorting.FillMachine

namespace OptimalSorting.CompletePredictorMachine
open Model Incidences Finset GeneralizedSorting Machine QueryRAM
open EdgeMatrixMachine (matrix)
open DenseNodeMachine (edges)
open FillMachine (readDirection)
open CallTrace Polynomial
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤104) : Fin r → Fin 104 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤104) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 104 => j.val) e)

def load : List (Op 104) := [.copy 64 103,.copy 65 78,.copy 66 77]
def store : List (Op 104) := [.copy 78 8,.clear 2,.pair 2 2 2]
def fill : Block 104 := .seq (.base (.pure (opsCode load))) (.seq (FillMachine.code.rename (low (by decide))) (.base (.pure (opsCode store))))
def code : Block 104 := .seq (.base (.pure (.op (.copy 103 76)))) (.seq (ScheduledPredictorMachine.code.rename (low (by decide)))
  (.branch 2 (.base (.pure .skip)) fill))

structure Returned (v : Result (Finset (Arc n))) (s : Store 104) : Prop where
  cap : s 79=Data.unary v.cap
  flag : s 2=Data.bit v.value.isSome
  matrix : ∀ S, v.value=some S → s 78=EdgeMatrixMachine.matrix S

theorem above {r : ℕ} (j : Fin 104) (b : Block r) (hr : r≤104) (hj : r≤j.val) : j∉(b.rename (low hr)).writes := by
  rw [Block.rename_writes]; intro hm; obtain ⟨v,_,rfl⟩ := mem_image.mp hm; exact Nat.not_le_of_gt v.isLt hj

set_option maxRecDepth 12000 in
theorem code_exec (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (F : Finset (Edge G)) (_hn : 2≤n)
    (cap i asks : ℕ) (_hc : cap≤caps.eval n) (h : Hidden G) (bits : ℕ → Bool) (s : Store 104)
    (_h76 : s 76=Data.unary n) (_h77 : s 77=edges F) (_h79 : s 79=Data.unary cap),
    ∃ v : Result (Finset (Arc n)), Traces (Schedule.complete F) h bits cap i (v.map (readDirection (G:=G))) ∧ i≤v.next ∧
      v.cap≤cap+ScheduledPredictorMachine.growth n ∧
      ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 code
        s i asks t v.next (asks+v.queries) c ∧ c≤P.eval n ∧ Returned v t := by
  obtain ⟨A,hA⟩ := ScheduledPredictorMachine.code_exec caps
  obtain ⟨B,hB⟩ := FillMachine.cost_poly
  refine ⟨A+B+23,?_⟩
  intro n G F hn cap i asks hc h bits s h76 h77 h79
  let a := (Op.copy (103:Fin 104) 76).apply s
  have ha : Exec (.op (.copy 103 76)) s a 1 := .op _ _
  obtain ⟨v,law,hi,cv,u,k,hu,hk,ur⟩ := hA F hn cap i asks hc h bits (a ∘ low (by decide)) h76 h77 h79
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) a rfl
  have br : ScheduledPredictorMachine.Returned v (b ∘ low (by decide)) := r ▸ ur
  let cont := fun p : Partial.Prediction G => Schedule.fill p.direction (edgeList p.pending)
  cases hv : v.value with
  | none =>
    have failed : (v.map OrdinaryRoundMachine.decode).value=none := by simp [Result.map,hv]
    have law' := @Traces.bind_reject _ _ _ _ _ _ _ _ _ _ law failed cont
    have flag : b 2=.nil := by simpa [hv,Data.bit] using br.flag
    have run := BlockExec.seq (.base (.pure ha i)) (BlockExec.seq hb (BlockExec.branch_nil (b:=fill) flag (.base (.pure (.skip b) _))))
    exact ⟨v.reject _,@law',hi,cv,b,_,run,by simp only [eval_add,eval_ofNat]; omega,br.cap,
      by simpa [Result.map,Result.reject,Data.bit] using flag,by simp [Result.reject]⟩
  | some z =>
    let S := FillMachine.filled h z.1 z.2
    let w : Result (Finset (Arc n)) := ⟨some S,z.1.card,v.cap,v.next⟩
    have reached : (v.map OrdinaryRoundMachine.decode).value=some (OrdinaryRoundMachine.decode z) := by simp [Result.map,hv]
    have wl : Traces (cont (OrdinaryRoundMachine.decode z)) h bits v.cap v.next (w.map (readDirection (G:=G))) :=
      @FillMachine.filled_trace _ _ h z.1 z.2 bits v.cap v.next
    have law' := @Traces.bind_reached _ _ _ _ _ _ _ _ _ _ law _ reached hi cont _ wl (le_refl _)
    have flag : b 2=Data.bit true := by simpa [hv] using br.flag
    obtain ⟨b77,b78⟩ := br.output z hv
    let d := opsRun load b
    have hd : Exec (opsCode load) b d 7 := opsCode_exec ..
    obtain ⟨y,l,hy,hl,y8⟩ := FillMachine.code_exec h z.1 z.2 bits v.next (asks+v.queries)
      (d ∘ low (r:=76) (by decide)) (by exact (hb.frame 103 (above _ _ _ (by decide))).trans h76) (by exact b78) (by exact b77)
    obtain ⟨f,hf,r'⟩ := hy.rename _ (low_inj _) d rfl
    let t := opsRun store f
    have ht : Exec (opsCode store) f t 7 := opsCode_exec ..
    have done := BlockExec.seq (.base (.pure hd _)) (BlockExec.seq hf (.base (.pure ht _)))
    have run := BlockExec.seq (.base (.pure ha i)) (BlockExec.seq hb (BlockExec.branch_pair (a:=.base (.pure .skip)) flag done))
    have qeq : asks+(v.prepend w).queries=asks+v.queries+z.1.card := (Nat.add_assoc ..).symm
    have cm := hB z.1
    refine ⟨v.prepend w,@law',hi,cv,t,_,qeq ▸ run,by simp only [eval_add,eval_ofNat]; omega,
      (hf.frame 79 (above _ _ _ (by decide))).trans br.cap,rfl,?_⟩
    intro R hR; obtain rfl := Option.some.inj hR
    exact (congrFun r' 8).trans y8

/-- Section 8 returns all directions on the same fair tape and legal oracle
as the abstract prediction program, with polynomial worst-case bit time. -/
theorem word_refinement (caps heaps : Polynomial ℕ) : ∃ fuel time : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n}
    (F : Finset (Edge G)) (_hn : 2≤n) (cap i asks : ℕ) (_hc : cap≤caps.eval n)
    (h : Hidden G) (bits : ℕ → Bool) (s : Store 104) (_h76 : s 76=Data.unary n) (_h77 : s 77=edges F)
    (_h79 : s 79=Data.unary cap) (heap : HeapState 104) (_rep : StoreRep heap s) (_hh : heap.heap.Bounded) (_hlen : heap.heap.length≤heaps.eval n),
    let r := code.wordResult (Repair.graph G) 0 1 13 heap (fuel.eval n) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) i asks
    ∃ v : Result (Finset (Arc n)), Traces (Schedule.complete F) h bits cap i (v.map (readDirection (G:=G))) ∧
      r.value.pc.val=code.codeSize ∧ r.nextBit=v.next ∧ r.queries=asks+v.queries ∧
      RAM.weightedInstructionBudget (RAM.wordWidth (code.compilationBound heap (fuel.eval n))) (8*fuel.eval n) ≤ time.eval n ∧
      r.value.state.readData v.cap (r.value.state.regs 79)=Data.unary v.cap ∧ r.value.state.readData 1 (r.value.state.regs 2)=Data.bit v.value.isSome ∧
      ∀ S, v.value=some S → r.value.state.readData (n*(2*n+1)) (r.value.state.regs 78)=matrix S := by
  obtain ⟨P,hP⟩ := code_exec caps
  refine ⟨P,8*P*(heaps+8*P+C (code.codeSize+108)),?_⟩
  intro n G F hn cap i asks hc h bits s h76 h77 h79 heap rep hh hlen
  obtain ⟨v,law,_,_,t,c,ht,hcost,ret⟩ := hP F hn cap i asks hc h bits s h76 h77 h79
  obtain ⟨pc,hi,hq,g,hg,hr⟩ := ht.compile_words (by decide) heap rep hh _ hcost
  have hb (b : Bool) : (Data.bit b).nodes≤1 := by cases b <;> decide
  refine ⟨v,@law,pc,hi,hq,?_,(representedWord_readData g t _ hg hr 79 _ (by rw [ret.cap,Data.unary_nodes])).trans ret.cap,
    (representedWord_readData g t _ hg hr 2 _ (ret.flag ▸ hb _)).trans ret.flag,?_⟩
  · simp only [eval_mul,eval_add,eval_C,eval_ofNat]; unfold RAM.weightedInstructionBudget RAM.wordWidth
    apply Nat.mul_le_mul_left; have hl := Nat.log2_le_self (code.compilationBound heap (P.eval n))
    dsimp only [Block.compilationBound] at hl ⊢; omega
  · intro S hv
    have out := ret.matrix S hv
    have hm := columnsData_nodes (directedColumns S) n (by
      intro col hcol; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hcol; simp [columnBits_length])
    rw [directedColumns_length] at hm
    exact (representedWord_readData g t _ hg hr 78 _ (out ▸ hm)).trans out

end OptimalSorting.CompletePredictorMachine
