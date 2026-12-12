import OptimalSorting.DenseRoundMachine

namespace OptimalSorting.DensePhaseMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open DenseRoundMachine (low low_inj Inputs Returned)
open OrdinaryRoundMachine (State decode)
open DenseNodeMachine (edges)
open CallTrace Polynomial
variable {n : ℕ} {G : Graph n}

def advance : Code 98 := .branch 2 (.op (.clear 97)) (.op (.right 97 97))
def body : Block 98 := .seq DenseRoundMachine.code (.base (.pure advance))
def loop : Block 98 := .loop 97 body
def save : List (Op 98) := [.copy 95 80,.copy 96 76,.copy 97 81]
def init : Code 98 := .seq (opsCode save) (PreparationMachine.init.rename (low (by decide)))
def code : Block 98 := .seq (.base (.pure init)) loop

theorem loop_exec (cut limit work growth : ℕ) (h : Hidden G) (bits : ℕ → Bool)
    (step : ∀ z : State G, ∀ cap i asks, cap≤limit → ∀ s, Inputs z cut cap s → ∃ v : Result (State G),
      Traces (Schedule.advance DenseBlock.densePredictor cut (decode z)) h bits cap i (v.map decode) ∧
      i≤v.next ∧ v.cap≤cap+growth ∧ ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits)
        0 1 13 DenseRoundMachine.code s i asks t v.next (asks+v.queries) c ∧ c≤work ∧ Returned v t)
    (k : ℕ) (z : State G) (cap i asks : ℕ) (allowed : cap+k*growth≤limit) (s : Store 98)
    (hs : Inputs z cut cap s) (hc : s 97=Data.unary k) (flag : s 2=Data.bit true) :
    ∃ v : Result (State G), Traces (RoundLoopMachine.program (Schedule.advance DenseBlock.densePredictor cut) k (decode z)) h bits cap i (v.map decode) ∧
      i≤v.next ∧ v.cap≤cap+k*growth ∧ ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits)
        0 1 13 loop s i asks t v.next (asks+v.queries) c ∧ c≤k*(work+4)+1 ∧ Returned v t := by
  induction k generalizing z cap i asks s with
  | zero =>
    exact ⟨CallTrace.pure z cap i,@traces_pure _ _ _ _ _ _ _ _,le_rfl,by simp [CallTrace.pure],
      s,1,.loop_nil hc,by simp,hs.allowance,flag,by rintro _ ⟨⟩; exact ⟨hs.pending,hs.direction⟩⟩
  | succ k ih =>
    obtain ⟨v,law,hi,cv,a,c,ha,ca,ret⟩ := step z cap i asks (by omega) s hs
    have a97 := (ha.frame 97 (DenseRoundMachine.outside _ (by decide))).trans hc
    let cont := RoundLoopMachine.program (G:=G) (Schedule.advance DenseBlock.densePredictor cut) k
    cases hv : v.value with
    | none =>
      have fail : (v.map decode).value=none := by simp [Result.map,hv]
      have law' := @Traces.bind_reject _ _ _ _ _ _ _ _ _ _ law fail cont
      have eq : (v.map decode).reject (Partial.Prediction G)=(v.reject (State G)).map decode := rfl
      rw [eq] at law'
      let t := (Op.clear (97:Fin 98)).apply a
      have ht : Exec advance a t 2 := Exec.branch_nil (by simpa [hv,Data.bit] using ret.flag) (.op _ _)
      have hz : t 97=.nil := rfl
      have run := BlockExec.loop_pair hc (BlockExec.seq ha (.base (.pure ht _))) (BlockExec.loop_nil hz)
      exact ⟨v.reject _,@law',hi,by change v.cap≤_; rw [Nat.succ_mul k]; omega,t,_,run,by rw [Nat.succ_mul k]; omega,
        ret.cap,by simpa [Result.reject,hv] using ret.flag,by simp [Result.reject]⟩
    | some x =>
      have flag' : a 2=Data.bit true := by simpa [hv] using ret.flag
      let b := (Op.right (97:Fin 98) 97).apply a
      have hb : Exec advance a b 2 := Exec.branch_pair flag' (.op _ _)
      have b97 : b 97=Data.unary k := by simp [b,Op.apply,a97,Data.unary,Data.right]
      obtain ⟨a77,a78⟩ := ret.output x hv
      have hin : Inputs x cut v.cap b := ⟨(ha.frame 96 (DenseRoundMachine.outside _ (by decide))).trans hs.vertices,
        (ha.frame 95 (DenseRoundMachine.outside _ (by decide))).trans hs.cutoff,a77,a78,ret.cap⟩
      obtain ⟨u,ul,ui,uc,t,l,ht,ct,tr⟩ := ih x v.cap v.next (asks+v.queries) (by rw [Nat.succ_mul k] at allowed; omega) b hin b97 flag'
      have reached : (v.map decode).value=some (decode x) := by simp [Result.map,hv]
      have law' := @Traces.bind_reached _ _ _ _ _ _ _ _ _ _ law (decode x) reached hi cont _ ul ui
      have eq : (v.map decode).prepend (u.map decode)=(v.prepend u).map decode := rfl
      rw [eq] at law'
      have run := BlockExec.loop_pair hc (BlockExec.seq ha (.base (.pure hb _))) ht
      refine ⟨v.prepend u,@law',hi.trans ui,?_,t,1+(1+c+2)+l,?_,?_,tr.cap,tr.flag,tr.output⟩
      · change u.cap≤_; rw [Nat.succ_mul k]; omega
      · simpa only [Result.prepend,Nat.add_assoc] using run
      · rw [Nat.succ_mul k]; omega

theorem code_exec (caps rounds : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (F : Finset (Edge G))
    (_hn : 2≤n) (cut k cap i asks : ℕ) (_hk : k≤rounds.eval n) (_hc : cap≤caps.eval n) (h : Hidden G) (bits : ℕ → Bool)
    (s : Store 98) (_h76 : s 76=Data.unary n) (_h77 : s 77=edges F) (_h79 : s 79=Data.unary cap)
    (_h80 : s 80=Data.unary cut) (_h81 : s 81=Data.unary k),
    ∃ v : Result (State G), Traces (Schedule.rounds DenseBlock.densePredictor cut F k) h bits cap i (v.map decode) ∧
      i≤v.next ∧ v.cap≤cap+k*DenseBlockMachine.growth n (Phases.height (Phases.L n)) ∧ ∃ t c,
      BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 code
        s i asks t v.next (asks+v.queries) c ∧ c≤P.eval n ∧ Returned v t := by
  obtain ⟨U,hU⟩ := DensePredictorMachine.growth_poly
  let lim := caps+rounds*U
  obtain ⟨A,hA⟩ := DenseRoundMachine.code_exec lim
  refine ⟨4*X+27+rounds*(A+4),?_⟩
  intro n G F hn cut k cap i asks hk hc h bits s h76 h77 h79 h80 h81
  let a := opsRun save s
  have ha : Exec (opsCode save) s a 7 := opsCode_exec ..
  obtain ⟨u,hu,hin,u2⟩ := PreparationMachine.init_exec F cut cap (a ∘ low (r:=82) (by decide)) h76 h77 h79 h80
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) a rfl
  have b76 : b 96=Data.unary n := (hb.frame 96 (by decide)).trans h76
  have b95 : b 95=Data.unary cut := (hb.frame 95 (by decide)).trans h80
  have b97 : b 97=Data.unary k := (hb.frame 97 (by decide)).trans h81
  have bin : Inputs (F,∅) cut cap b := ⟨b76,b95,(congrFun r 77).trans hin.pending,
    (congrFun r 78).trans hin.direction,(congrFun r 79).trans hin.allowance⟩
  let g := DenseBlockMachine.growth n (Phases.height (Phases.L n))
  have budget : cap+k*g≤lim.eval n := by simp only [lim,eval_add,eval_mul]; exact Nat.add_le_add hc (Nat.mul_le_mul hk (hU n hn))
  obtain ⟨v,law,hi,cv,t,l,ht,cl,tr⟩ := loop_exec cut (lim.eval n) (A.eval n) g h bits (fun z c i a hcap s hin =>
    hA z hn cut c i a hcap h bits s hin) k (F,∅) cap i asks budget b bin b97 ((congrFun r 2).trans u2)
  rw [RoundLoopMachine.rounds_eq]
  refine ⟨v,@law,hi,cv,t,_,BlockExec.seq (.base (.pure (Exec.seq ha hb) _)) ht,?_,tr⟩
  simp only [eval_add,eval_mul,eval_ofNat,eval_X]; have hh := Nat.mul_le_mul_right (A.eval n+4) hk; omega

end OptimalSorting.DensePhaseMachine
