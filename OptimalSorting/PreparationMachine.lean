import OptimalSorting.RoundLoopMachine

namespace OptimalSorting.PreparationMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open CallTrace Polynomial
open OrdinaryRoundMachine (State decode Inputs Returned)
variable {n : ℕ} {G : Graph n}

def initRegs : Fin 26 → Fin 82 := Fin.castLE (by decide)
theorem init_inj : Function.Injective initRegs := fun _ _ e => Fin.ext (congrArg (fun j : Fin 82 => j.val) e)
def init : Code 82 := .seq (.op (.copy 23 76)) (.seq (QueryListMachine.emptyCode.rename initRegs) (opsCode [.copy 78 8,.clear 2,.pair 2 2 2]))
def code : Block 82 := .seq (.base (.pure init)) (RoundLoopMachine.code OrdinaryRoundMachine.code)
def result (F : Finset (Edge G)) (cut k cap i : ℕ) (h : Hidden G) (bits : ℕ → Bool) :=
  RoundLoopMachine.result (fun z c j => OrdinaryRoundMachine.result z cut c j h bits) k (F,∅) cap i

theorem init_exec (F : Finset (Edge G)) (cut cap : ℕ) (s : Store 82) (hn : s 76=Data.unary n)
    (hf : s 77=DenseNodeMachine.edges F) (hc : s 79=Data.unary cap) (hcut : s 80=Data.unary cut) :
    ∃ d, Exec init s d (4*n+17) ∧ Inputs (F,∅) cut cap (d ∘ RoundLoopMachine.low) ∧ d 2=Data.bit true := by
  let a := (Op.copy (23:Fin 82) 76).apply s
  have ha : Exec (.op (.copy 23 76)) s a 1 := .op _ _
  obtain ⟨u,hu,u8⟩ := QueryListMachine.empty_code (a ∘ initRegs) (by exact hn)
  obtain ⟨b,hb,r⟩ := hu.rename _ init_inj a rfl
  let ops : List (Op 82) := [.copy 78 8,.clear 2,.pair 2 2 2]
  let d := opsRun ops b
  have hd : Exec (opsCode ops) b d 7 := opsCode_exec ..
  have run := Exec.seq ha (Exec.seq hb hd)
  refine ⟨d,?_,⟨(run.frame 76 (by decide)).trans hn,(run.frame 77 (by decide)).trans hf,(congrFun r 8).trans u8,
    (run.frame 79 (by decide)).trans hc,(run.frame 80 (by decide)).trans hcut⟩,rfl⟩
  convert run using 1; omega

theorem growth_poly : ∃ P : Polynomial ℕ, ∀ n, OrdinaryPredictorMachine.growth n≤P.eval n := by
  obtain ⟨U,hU⟩ := ScreenTime.stage_input 0
  refine ⟨C (2^87)*X+3*((3*X^2+2)*U),?_⟩
  intro n; simp only [OrdinaryPredictorMachine.growth,CoarseCountMachine.count_eq,eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_ofNat]
  have hh := hU n; gcongr; omega

theorem code_exec (caps rounds : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (F : Finset (Edge G))
    (cut k cap i asks : ℕ) (_hc : cap≤caps.eval n) (_hk : k≤rounds.eval n) (h : Hidden G) (bits : ℕ → Bool)
    (s : Store 82) (_hn : s 76=Data.unary n) (_hf : s 77=DenseNodeMachine.edges F) (_cap : s 79=Data.unary cap)
    (_cut : s 80=Data.unary cut) (_count : s 81=Data.unary k),
    let v := result F cut k cap i h bits
    Traces (Preparation.prepare F cut k) h bits cap i (v.map decode) ∧ i≤v.next ∧ v.cap≤cap+k*OrdinaryPredictorMachine.growth n ∧
      ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 code
        s i asks t v.next (asks+v.queries) c ∧ c≤P.eval n ∧ Returned v (t ∘ RoundLoopMachine.low) ∧ t 76=s 76 ∧ t 80=s 80 := by
  obtain ⟨U,hU⟩ := growth_poly
  let lim := caps+rounds*U
  obtain ⟨A,hA⟩ := OrdinaryRoundMachine.code_exec lim
  refine ⟨4*X+19+rounds*(A+8),?_⟩
  intro n G F cut k cap i asks hc hk h bits s hn hf hcap hcut count
  let step := fun z : State G => fun c j => OrdinaryRoundMachine.result z cut c j h bits
  have spec : RoundLoopMachine.Step cut (lim.eval n) (A.eval n) (OrdinaryPredictorMachine.growth n) h bits OrdinaryRoundMachine.code
      (Preparation.step cut) step := ⟨fun z c j => OrdinaryRoundMachine.cap_bound z cut c j h bits,
      fun z c j a bound regs hin => hA z cut c j a bound h bits regs hin⟩
  obtain ⟨d,hd,din,d2⟩ := init_exec F cut cap s hn hf hcap hcut
  have ok : cap+k*OrdinaryPredictorMachine.growth n≤lim.eval n := by
    simp only [lim,eval_add,eval_mul]; exact Nat.add_le_add hc (Nat.mul_le_mul hk (hU n))
  obtain ⟨law,hi,cap',t,l,ht,hl,tr,t76,t80⟩ := RoundLoopMachine.loop_exec spec k (F,∅) cap i asks ok d din ((hd.frame 81 (by decide)).trans count) d2
  rw [RoundLoopMachine.prepare_eq]
  refine ⟨@law,hi,cap',t,_,BlockExec.seq (.base (.pure hd i)) ht,?_,tr,t76.trans (hd.frame 76 (by decide)),t80.trans (hd.frame 80 (by decide))⟩
  simp only [eval_add,eval_mul,eval_X,eval_ofNat]
  have hh := Nat.mul_le_mul_right (A.eval n+8) hk; omega

end OptimalSorting.PreparationMachine
