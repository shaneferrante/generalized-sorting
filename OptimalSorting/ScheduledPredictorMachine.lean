import OptimalSorting.DensePhaseMachine
import OptimalSorting.PhaseParametersMachine

namespace OptimalSorting.ScheduledPredictorMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhaseParametersMachine (low low_inj)
open DenseNodeMachine (edges)
open OrdinaryRoundMachine (State decode)
open EdgeMatrixMachine (matrix)
open CallTrace Polynomial Phases
variable {n : ℕ} {G : Graph n}

def nextPhase : List (Op 103) := [.copy 101 77,.copy 102 78,.copy 76 100,.copy 80 98,.copy 81 99]
def load : List (Op 103) := [.copy 64 100,.copy 65 102,.copy 66 101,.copy 67 78,.copy 68 77]
def store : List (Op 103) := [.copy 77 22,.copy 78 71,.clear 2,.pair 2 2 2]
def merge : Code 103 := .seq (opsCode load) (.seq (StateMergeMachine.code.rename (low (by decide))) (opsCode store))
def finish : Block 103 := .seq (.base (.pure (opsCode nextPhase))) (.seq (PreparationMachine.code.rename (low (by decide)))
  (.branch 2 (.base (.pure .skip)) (.base (.pure merge))))
def code : Block 103 := .seq (.base (.pure PhaseParametersMachine.code)) (.seq (DensePhaseMachine.code.rename (low (by decide)))
  (.branch 2 (.base (.pure .skip)) finish))

structure Returned (v : Result (State G)) (s : Store 103) : Prop where
  cap : s 79=Data.unary v.cap
  flag : s 2=Data.bit v.value.isSome
  output : ∀ z, v.value=some z → s 77=edges z.1 ∧ s 78=matrix z.2

theorem above {r : ℕ} (j : Fin 103) (block : Block r) (hr : r≤103) (hj : r≤j.val) : j∉(block.rename (low hr)).writes := by
  rw [Block.rename_writes]; intro hm; obtain ⟨v,_,rfl⟩ := mem_image.mp hm; exact Nat.not_le_of_gt v.isLt hj

set_option maxRecDepth 12000 in
theorem merge_exec (z x : State G) (s : Store 103) (hn : s 100=Data.unary n) (h101 : s 101=edges z.1) (h102 : s 102=matrix z.2)
    (h77 : s 77=edges x.1) (h78 : s 78=matrix x.2) :
    ∃ t c, Exec merge s t c ∧ c≤StateMergeMachine.budget n z.1.card x.1.card+22 ∧
      t 77=edges (StateMergeMachine.merge z x).1 ∧ t 78=matrix (StateMergeMachine.merge z x).2 ∧ t 2=Data.bit true := by
  let d := opsRun load s
  have hd : Exec (opsCode load) s d 11 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,u22,u71⟩ := StateMergeMachine.code_exec z x (d ∘ low (r:=76) (by decide))
    (by exact hn) (by exact h102) (by exact h101) (by exact h78) (by exact h77)
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) d rfl
  let t := opsRun store b
  have ht : Exec (opsCode store) b t 9 := opsCode_exec ..
  exact ⟨t,_,Exec.seq hd (Exec.seq hb ht),by omega,(congrFun r 22).trans u22,(congrFun r 71).trans u71,rfl⟩

def growth (n : ℕ) := denseCount (L n)*DenseBlockMachine.growth n (height (L n))+finishCount (L n)*OrdinaryPredictorMachine.growth n

theorem growth_poly : ∃ P : Polynomial ℕ, ∀ n, 2≤n → growth n≤P.eval n := by
  obtain ⟨A,hA⟩ := DensePredictorMachine.growth_poly
  obtain ⟨B,hB⟩ := PreparationMachine.growth_poly
  refine ⟨2*(X+2)*A+(X+4)^3*B,?_⟩
  intro n hn; simp only [growth,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat]
  exact Nat.add_le_add (Nat.mul_le_mul (PhaseParameterProgram.dense_count n) (hA n hn)) (Nat.mul_le_mul (PhaseParameterProgram.finish_count n) (hB n))

set_option maxRecDepth 16000 in
theorem code_exec (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (F : Finset (Edge G)) (_hn : 2≤n)
    (cap i asks : ℕ) (_hc : cap≤caps.eval n) (h : Hidden G) (bits : ℕ → Bool) (s : Store 103)
    (_h76 : s 76=Data.unary n) (_h77 : s 77=edges F) (_h79 : s 79=Data.unary cap),
    ∃ v : Result (State G), Traces (Schedule.stages F) h bits cap i (v.map decode) ∧ i≤v.next ∧ v.cap≤cap+growth n ∧
      ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 code
        s i asks t v.next (asks+v.queries) c ∧ c≤P.eval n ∧ Returned v t := by
  obtain ⟨D,hD⟩ := PhaseParametersMachine.code_exec
  obtain ⟨U,hU⟩ := DensePredictorMachine.growth_poly
  obtain ⟨A,hA⟩ := DensePhaseMachine.code_exec caps (2*(X+2))
  let lim := caps+2*(X+2)*U
  obtain ⟨B,hB⟩ := PreparationMachine.code_exec lim ((X+4)^3)
  obtain ⟨T,hT⟩ := StateMergeMachine.cost_poly
  refine ⟨D+A+B+T+44,?_⟩
  intro n G F hn cap i asks hc h bits s h76 h77 h79
  obtain ⟨a,k,ha,hk,par,a76,a77,a79⟩ := hD n hn s h76
  obtain ⟨v,law,hi,cv,u,c,hu,uc,tr⟩ := hA F hn _ _ cap i asks (by simpa using PhaseParameterProgram.dense_count n) hc h bits (a ∘ low (r:=98) (by decide))
    (a76.trans h76) (a77.trans h77) (a79.trans h79) par.denseCut par.denseK
  change Traces (Schedule.densePhase F) h bits cap i (v.map decode) at law
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) a rfl
  have ret : DenseRoundMachine.Returned v (b ∘ low (by decide)) := r ▸ tr
  have save (j : Fin 103) (hj : 98≤j.val) := hb.frame j (above _ _ _ hj)
  let cont := fun p : Partial.Prediction G => (Schedule.finishPhase p.pending).map (Preparation.merge p)
  have vc : v.cap≤lim.eval n := by
    simp only [lim,eval_add,eval_mul,eval_X,eval_ofNat]
    exact cv.trans (Nat.add_le_add hc (Nat.mul_le_mul (PhaseParameterProgram.dense_count n) (hU n hn)))
  cases hx : v.value with
  | none =>
    have fail : (v.map decode).value=none := by simp [Result.map,hx]
    have hl := @Traces.bind_reject _ _ _ _ _ _ _ _ _ _ law fail cont
    have eq : (v.map decode).reject (Partial.Prediction G)=(v.reject (State G)).map decode := rfl
    rw [eq] at hl
    have flag : b 2=.nil := by simpa [hx,Data.bit] using ret.flag
    have run := BlockExec.seq (.base (.pure ha i)) (BlockExec.seq hb (BlockExec.branch_nil (b:=finish) flag (.base (.pure (.skip b) _))))
    exact ⟨v.reject _,@hl,hi,by change v.cap≤_; unfold growth; omega,b,_,run,by simp only [eval_add,eval_ofNat]; omega,
      ret.cap,by simpa [Result.reject,Data.bit] using flag,by simp [Result.reject]⟩
  | some z =>
    have reached : (v.map decode).value=some (decode z) := by simp [Result.map,hx]
    have flag : b 2=Data.bit true := by simpa [hx] using ret.flag
    obtain ⟨b77,b78⟩ := ret.output z hx
    let d := opsRun nextPhase b
    have hd : Exec (opsCode nextPhase) b d 11 := opsCode_exec ..
    let w := PreparationMachine.result z.1 (2^32*L n) (finishCount (L n)) v.cap v.next h bits
    obtain ⟨wl,wi,wc,y,l,hy,yc,yr,_,_⟩ := hB z.1 _ _ v.cap v.next (asks+v.queries) vc
      (by simpa using PhaseParameterProgram.finish_count n) h bits (d ∘ low (r:=82) (by decide))
      (by exact (save 100 (by decide)).trans par.vertices) (by exact b77) (by exact ret.cap)
      (by exact (save 98 (by decide)).trans par.finishCut) (by exact (save 99 (by decide)).trans par.finishK)
    change Traces _ h bits v.cap v.next (w.map decode) at wl
    rw [← PreparationMachine.finish_program] at wl
    obtain ⟨f,hf,r'⟩ := hy.rename _ (low_inj _) d rfl
    have fr : OrdinaryRoundMachine.Returned w ((f ∘ low (by decide)) ∘ RoundLoopMachine.low) := r' ▸ yr
    let o := v.prepend (w.map (StateMergeMachine.merge z))
    have tail := @Traces.map _ _ _ _ _ _ _ _ _ _ wl (Preparation.merge (decode z))
    have tl := @Traces.bind_reached _ _ _ _ _ _ _ _ _ _ law (decode z) reached hi cont _ tail wi
    have eq : (v.map decode).prepend ((w.map decode).map (Preparation.merge (decode z)))=o.map decode := by
      cases hw : w.value <;> simp [o,Result.prepend,Result.map,hw,StateMergeMachine.decode_merge]
    rw [eq] at tl
    change w.cap≤v.cap+finishCount (L n)*OrdinaryPredictorMachine.growth n at wc
    refine ⟨o,@tl,hi.trans wi,by change w.cap≤_; unfold growth; omega,?_⟩
    have qeq : asks+o.queries=asks+v.queries+w.queries := by simp [o,Result.prepend,Result.map,Nat.add_assoc]
    cases hw : w.value with
    | none =>
      have f2 : f 2=.nil := by simpa [hw,Data.bit] using fr.flag
      have done := BlockExec.seq (.base (.pure hd _)) (BlockExec.seq hf (BlockExec.branch_nil (b:=.base (.pure merge)) f2 (.base (.pure (.skip f) _))))
      have run := BlockExec.seq (.base (.pure ha i)) (BlockExec.seq hb (BlockExec.branch_pair (a:=.base (.pure .skip)) flag done))
      exact ⟨f,_,qeq ▸ run,by simp only [eval_add,eval_ofNat]; omega,fr.cap,
        by simpa [o,Result.prepend,Result.map,hw,Data.bit] using f2,by simp [o,Result.prepend,Result.map,hw]⟩
    | some x =>
      obtain ⟨f77,f78⟩ := fr.value x hw
      have f2 : f 2=Data.bit true := by simpa [hw] using fr.flag
      have keep (j : Fin 103) (hj : 82≤j.val) := hf.frame j (above _ _ _ hj)
      obtain ⟨t,m,ht,hm,t77,t78,t2⟩ := merge_exec z x f ((keep 100 (by decide)).trans ((save 100 (by decide)).trans par.vertices))
        ((keep 101 (by decide)).trans b77) ((keep 102 (by decide)).trans b78) f77 f78
      have done := BlockExec.seq (.base (.pure hd _)) (BlockExec.seq hf (BlockExec.branch_pair (a:=.base (.pure .skip)) f2 (.base (.pure ht _))))
      have run := BlockExec.seq (.base (.pure ha i)) (BlockExec.seq hb (BlockExec.branch_pair (a:=.base (.pure .skip)) flag done))
      have cm := hT z x
      refine ⟨t,_,qeq ▸ run,by simp only [eval_add,eval_ofNat]; omega,(ht.frame 79 (by decide)).trans fr.cap,
        by simpa [o,Result.prepend,Result.map,hw] using t2,?_⟩
      intro a ha; obtain rfl : StateMergeMachine.merge z x=a := by simpa [o,Result.prepend,Result.map,hw] using ha
      exact ⟨t77,t78⟩

end OptimalSorting.ScheduledPredictorMachine
