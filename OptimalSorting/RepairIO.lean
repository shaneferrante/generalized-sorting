import OptimalSorting.RepairEffects

namespace OptimalSorting.RepairEffects
open Model GeneralizedSorting Machine QueryRAM
open RepairProcedures (Budget)
open RepairTape (observe)
variable {n : ℕ} {G : Graph n} {α : Type}

def optionData (enc : α → Data) : Option α → Data
  | none => .nil
  | some x => .pair (enc x) .nil

def askArgs : List (Op 32) := [.left 4 0,.right 5 0,.clear 0,.clear 1,.clear 13]
def ask : Routine := ⟨.seq (.base (.pure (opsCode askArgs))) (.seq (.ask 4 5 2) (.base (.pure (.op (.copy 0 2))))),2*.size+16⟩

theorem ask_ok (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (e : Query (Repair.graph G)) :
    Implements ask h bits i (.pair (Data.unary e.tail.val) (Data.unary e.head.val)) (.ask e QueryProgram.ret) Data.bit := by
  intro s q hs
  let a := opsRun askArgs s
  have ha : Exec (opsCode askArgs) s a 11 := opsCode_exec ..
  have he := BlockExec.ask (G:=Repair.graph G) (oracle:=fun v => v.answer (Repair.hidden h)) (tape:=SamplerWork.coinTape bits)
    (c:=0) (x:=1) (y:=13) e 4 5 2 a i q (by simp [a,askArgs,opsRun,Op.apply,hs,Data.left]) (by simp [a,askArgs,opsRun,Op.apply,hs,Data.right])
    ⟨rfl,rfl,rfl⟩ (by decide) (by decide)
  let t := Function.update a (2:Fin 32) (Data.bit (e.answer (Repair.hidden h)))
  have ht : Exec (.op (.copy 0 2)) t ((Op.copy 0 2).apply t) 1 := .op _ _
  exact ⟨_,_,BlockExec.seq (.base (.pure ha i)) (BlockExec.seq he (.base (.pure ht i))),by change _≤2*n+16; have := e.tail.isLt; have := e.head.isLt; omega,
    by simp [observe,QueryProgram.run,Op.apply,t],by simp [Op.apply,t,a,askArgs,opsRun]⟩

def low {r : ℕ} (h : r≤31) := RepairProcedures.low (r:=r) h
def samplerSetup : List (Op 32) := [.copy 28 0,.left 0 28]
def drawArgs : List (Op 32) := [.copy 7 1,.right 12 28]
def lookupArgs : List (Op 32) := [.left 0 10,.left 1 28]
def someCode : Code 32 := .seq (opsCode lookupArgs) (.seq (lookupCode.rename (low (by decide))) (opsCode [.clear 0,.pair 0 2 0]))
def finish : Code 32 := .branch 10 (.op (.clear 0)) someCode
def sample : Routine := ⟨.seq (.base (.pure (opsCode samplerSetup))) (.seq (.base (.pure (lengthCode.rename (low (by decide)))))
  (.seq (.base (.pure (opsCode drawArgs))) (.seq (.base (UniformDrawMachine.draw.rename (low (by decide)))) (.base (.pure finish))))),
  (9*(.size+1))*(44*(.size^2)^2+87*.size^2+94)+8*.size^2+40⟩

theorem finish_run (enc : α → Data) (xs : List α) (choice : Option (Fin xs.length)) (s : Store 32)
    (hs : (s 28).left=Data.list (xs.map enc)) (hc : s 10=Data.optionUnary (choice.map Fin.val)) :
    ∃ t c, Exec finish s t c ∧ c≤4*xs.length+16 ∧ t 0=optionData enc (choice.map xs.get) := by
  cases choice with
  | none => exact ⟨_,_,Exec.branch_nil hc (.op _ s),by omega,by simp [optionData,Op.apply]⟩
  | some j =>
    let a := opsRun lookupArgs s
    have ha : Exec (opsCode lookupArgs) s a 5 := opsCode_exec ..
    have ha0 : a 0=Data.unary j.val := by simp [a,lookupArgs,opsRun,Op.apply,hc,Data.optionUnary,Data.left]
    have ha1 : a 1=Data.list (xs.map enc) := by simpa [a,lookupArgs,opsRun,Op.apply] using hs
    obtain ⟨u,he,u2,_,_⟩ := lookupCode_exec j.val (xs.map enc) (a ∘ low (r:=3) (by decide)) ha0 ha1
    obtain ⟨b,hb,r⟩ := he.rename _ (RepairProcedures.low_inj _) a rfl
    have b2 : b 2=enc (xs.get j) := (congrFun r 2).trans (by simpa [List.getElem?_eq_getElem j.isLt] using u2)
    let ops : List (Op 32) := [.clear 0,.pair 0 2 0]
    have ht : Exec (opsCode ops) b (opsRun ops b) 5 := opsCode_exec ..
    exact ⟨_,_,Exec.branch_pair hc (Exec.seq ha (Exec.seq hb ht)),by have := j.isLt; omega,
      by simp [ops,opsRun,Op.apply,b2,optionData]⟩

theorem sample_ok (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (enc : α → Data) (xs : List α) (trials : ℕ)
    (hm : xs.length≤n^2) (hk : trials≤9*(n+1)) :
    Implements sample h bits i (.pair (Data.list (xs.map enc)) (Data.unary trials))
      (QueryProgram.fromBits _ (sampleListProgram xs trials)) (optionData enc) := by
  unfold Implements; rw [RepairTape.observe_fromBits]
  simp only [sampleListProgram,BitProgram.run_map]
  intro s asks hs
  let a := opsRun samplerSetup s
  have ha : Exec (opsCode samplerSetup) s a 5 := opsCode_exec ..
  obtain ⟨u,hu,u1,_⟩ := lengthCode_exec (xs.map enc) (a ∘ low (r:=3) (by decide)) (by simp [low,RepairProcedures.low,a,samplerSetup,opsRun,Op.apply,hs,Data.left])
  obtain ⟨b,hb,r⟩ := hu.rename _ (RepairProcedures.low_inj _) a rfl
  simp only [List.length_map] at hb u1
  let d := opsRun drawArgs b
  have hd : Exec (opsCode drawArgs) b d 5 := opsCode_exec ..
  have b28 : b 28=.pair (Data.list (xs.map enc)) (Data.unary trials) := (hb.frame 28 (by decide)).trans hs
  obtain ⟨u,c,hu,hc,u10⟩ := UniformDrawMachine.draw_exec xs.length trials (d ∘ low (r:=26) (by decide))
    (by exact (congrFun r 1).trans u1) (by simp [low,RepairProcedures.low,d,drawArgs,opsRun,Op.apply,b28,Data.right]) (SamplerWork.coinTape bits) i
  obtain ⟨f,hf,r'⟩ := hu.rename _ (RepairProcedures.low_inj _) d rfl
  let z := (boundedUniformProgram xs.length trials).run (SamplerWork.coinTape bits) i
  obtain ⟨t,l,ht,hl,t0⟩ := finish_run enc xs z.1 f (by rw [(hf.frame 28 (by decide)).trans b28]; rfl) ((congrFun r' 10).trans u10)
  have run : BlockExec (Repair.graph G) (fun v => v.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 sample.code s i asks t z.2 asks _ := BlockExec.seq (BlockExec.base (RandomRAM.BlockExec.pure ha i)) (BlockExec.seq (.base (.pure hb _))
    (BlockExec.seq (.base (.pure hd _)) (BlockExec.seq (.base hf) (.base (.pure ht _)))))
  refine ⟨t,_,run,?_,t0,(ht.frame 31 (by decide)).trans ((hf.frame 31 (by decide)).trans ((hb.frame 31 (by decide)).trans rfl))⟩
  change _≤(9*(n+1))*(44*(n^2)^2+87*n^2+94)+8*n^2+40
  have hd' : UniformDrawMachine.budget xs.length trials≤(9*(n+1))*(44*(n^2)^2+87*n^2+94)+3 := by
    unfold UniformDrawMachine.budget UniformDrawMachine.trialBound; rw [Nat.add_assoc (44*xs.length^2+87*xs.length) 90 4]; gcongr
  omega

end OptimalSorting.RepairEffects
