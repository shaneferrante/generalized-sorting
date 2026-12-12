import OptimalSorting.DenseBlockMachine

namespace OptimalSorting.DenseBlockMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open DenseNodeMachine (edges)
open OrdinaryRoundMachine (State decode)
open CallTrace Polynomial
variable {n : ℕ} {G : Graph n}

def growth (n k : ℕ) := Dense.B k*OrdinaryPredictorMachine.growth n+VisitStackMachine.units k*DenseNodeMachine.growth n

set_option maxRecDepth 16000 in
theorem code_exec (caps heights : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n}
    (F : Finset (Edge G)) (cut M k cap i asks : ℕ) (_hk : Dense.B k≤heights.eval n)
    (_hQ : Dense.Q k≤(2*(n+1))^7) (_hM : M≤(2*(n+1))^7) (_hc : cap≤caps.eval n)
    (h : Hidden G) (bits : ℕ → Bool) (s : Store 93) (_hs : Inputs F cut M k cap s),
    ∃ v : Result (State G), Traces (DenseBlock.block F cut M k) h bits cap i (v.map decode) ∧ i≤v.next ∧ v.cap≤cap+growth n k ∧
      ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 code
        s i asks t v.next (asks+v.queries) c ∧ c≤P.eval n ∧ Returned v t := by
  obtain ⟨A,hA⟩ := PreparationMachine.code_exec caps heights
  obtain ⟨U,hU⟩ := PreparationMachine.growth_poly
  let lim := caps+heights*U
  obtain ⟨B,hB⟩ := VisitStackMachine.root_exec lim heights
  obtain ⟨T,hT⟩ := VisitStackMachine.set_costs
  refine ⟨A+B+2*T+15,?_⟩
  intro n G F cut M k cap i asks hk hQ hM hc h bits s hs
  let v := PreparationMachine.result F cut (Dense.B k) cap i h bits
  let a := opsRun save s
  have ha : Exec (opsCode save) s a 5 := opsCode_exec ..
  obtain ⟨law,hi,cv,u,c,hu,uc,ret,u76,_⟩ := hA F cut (Dense.B k) cap i asks hc hk h bits (a ∘ low (r:=82) (by decide))
    hs.vertices hs.edgesReg hs.allowance hs.cutoff hs.rounds
  change Traces (Preparation.prepare F cut (Dense.B k)) h bits cap i (v.map decode) at law
  change v.cap≤cap+Dense.B k*OrdinaryPredictorMachine.growth n at cv
  change i≤v.next at hi
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) a rfl
  have ret' : OrdinaryRoundMachine.Returned v ((b ∘ low (by decide)) ∘ RoundLoopMachine.low) := r ▸ ret
  have big (j : Fin 93) (hj : 82≤j.val) : b j=a j := hb.frame j (above _ _ _ hj)
  have b76 : b 76=Data.unary n := (congrFun r 76).trans (u76.trans hs.vertices)
  have vc : v.cap≤lim.eval n := by
    simp only [lim,eval_add,eval_mul]; exact cv.trans (Nat.add_le_add hc (Nat.mul_le_mul hk (hU n)))
  have capBound : v.cap≤cap+growth n k := by unfold growth; omega
  cases hx : v.value with
  | none =>
    have flag : b 2=.nil := by simpa [hx,Data.bit] using ret'.flag
    have fail : (v.map decode).value=none := by simp [Result.map,hx]
    have hl := @Traces.bind_reject _ _ _ _ _ _ _ _ _ _ law fail (DenseBlock.commit F cut M k)
    let o := v.reject (State G)
    have defeq : (v.map decode).reject (Partial.Prediction G) = o.map decode := rfl
    rw [defeq] at hl
    have exec := BlockExec.seq (.base (.pure ha i)) (BlockExec.seq hb (BlockExec.branch_nil (b:=commit) flag (.base (.pure (.skip b) _))))
    exact ⟨o,@hl,hi,capBound,b,_,exec,by simp only [eval_add,eval_mul,eval_ofNat]; omega,
      ⟨ret'.cap,by simpa [o,Result.reject,Data.bit] using flag,by simp [o,Result.reject]⟩⟩
  | some z =>
    have reached : (v.map decode).value=some (decode z) := by simp [Result.map,hx]
    have flag : b 2=Data.bit true := by simpa [hx] using ret'.flag
    obtain ⟨z77,z78⟩ := ret'.value z hx
    obtain ⟨d,j,hd,hj,pub,d77,d82,d92⟩ := enter_exec F z cut M k b b76 z77 z78 ((big 88 (by decide)).trans hs.edgesReg)
      ((big 89 (by decide)).trans hs.height) ((big 90 (by decide)).trans hs.root) ((big 91 (by decide)).trans hs.cutoff)
    obtain ⟨w,wlaw,wi,wc,y,l,hy,yc,py,ey⟩ := hB (F \ z.1) z.2 (decode z).direction (fun _ => rfl) k cut M v.cap v.next
      (asks+v.queries) hk hQ hM vc h bits (d ∘ low (r:=88) (by decide)) pub d77 ((hd.frame 79 (by decide)).trans ret'.cap) d82
    obtain ⟨f,hf,r'⟩ := hy.rename _ (low_inj _) d rfl
    have returned : VisitStackMachine.Exit (F \ z.1) .nil w (f ∘ low (by decide)) := r' ▸ ey
    have fp : VisitStackMachine.Public z.2 cut M (f ∘ low (by decide)) := r' ▸ py
    let o := v.prepend (w.map (combined z F))
    have tailLaw := @commit_law _ _ F z cut M k v.cap v.next h bits w wlaw
    have hl := @Traces.bind_reached _ _ _ _ _ _ _ _ _ _ law (decode z) reached hi (DenseBlock.commit F cut M k) _ tailLaw wi
    have exactResult : (v.map decode).prepend ((w.map (combined z F)).map decode)=o.map decode := rfl
    rw [exactResult] at hl
    refine ⟨o,@hl,hi.trans wi,by change w.cap≤_; unfold growth; omega,?_⟩
    have queryEq : asks+o.queries=asks+v.queries+w.queries := by simp [o,Result.prepend,Result.map,Nat.add_assoc]
    have dx := (hT F z.1 F).1
    cases hw : w.value with
    | none =>
      have f2 : f 2=.nil := by simpa [hw,Data.bit] using returned.flag
      have done := BlockExec.seq (.base (.pure hd _)) (BlockExec.seq hf (BlockExec.branch_nil (b:=.base (.pure finish)) f2 (.base (.pure (.skip f) _))))
      have run := BlockExec.seq (.base (.pure ha i)) (BlockExec.seq hb (BlockExec.branch_pair (a:=.base (.pure .skip)) flag done))
      exact ⟨f,_,queryEq ▸ run,by simp only [eval_add,eval_mul,eval_ofNat]; omega,returned.cap,
        by simpa [o,Result.prepend,Result.map,hw,Data.bit] using f2,by simp [o,Result.prepend,Result.map,hw]⟩
    | some Y =>
      have f2 : f 2=Data.bit true := by simpa [hw] using returned.flag
      have f88 := (hf.frame 88 (above _ _ _ (by decide))).trans ((hd.frame 88 (by decide)).trans ((big 88 (by decide)).trans hs.edgesReg))
      have f92 := (hf.frame 92 (above _ _ _ (by decide))).trans d92
      obtain ⟨t,m,ht,hm,t77,t78,t2,t79⟩ := finish_exec F z Y f fp.vertices f88 f92 (returned.pending Y hw)
      have done := BlockExec.seq (.base (.pure hd _)) (BlockExec.seq hf (BlockExec.branch_pair (a:=.base (.pure .skip)) f2 (.base (.pure ht _))))
      have run := BlockExec.seq (.base (.pure ha i)) (BlockExec.seq hb (BlockExec.branch_pair (a:=.base (.pure .skip)) flag done))
      have dy := (hT F z.1 Y.val).2
      refine ⟨t,_,queryEq ▸ run,by simp only [eval_add,eval_mul,eval_ofNat]; omega,
        t79.trans returned.cap,by simpa [o,Result.prepend,Result.map,hw] using t2,?_⟩
      intro x hx'
      obtain rfl : combined z F Y=x := by simpa [o,Result.prepend,Result.map,hw] using hx'
      exact ⟨t77,t78.trans fp.direction⟩

end OptimalSorting.DenseBlockMachine
