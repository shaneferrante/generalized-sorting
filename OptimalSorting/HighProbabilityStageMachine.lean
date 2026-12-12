import OptimalSorting.HighProbabilityMiddle
import OptimalSorting.StageCallRAM
import OptimalSorting.StageCallState
import OptimalSorting.DenseParametersMachine

/-! Screened ordinary calls running with the witness rates of the middle and
low-density phases. Only the witness entries of the integer bank change. -/
set_option maxRecDepth 18000

namespace OptimalSorting.HighProbability.StageMachine
open GeneralizedSorting Machine QueryRAM Polynomial Model PairParameters Phases
open ParameterProgram (Values Safe Special)
open DenseParametersMachine (I lit op)
open StageParametersMachine (program entry)
open StageCallMachine (Parameters)
variable {n : ℕ} {G : Graph n}

def rate (low : Bool) (n D : ℕ) : ℕ → ℕ := if low then lowRate D (L n) else middleRate D
def power (j : ℕ) := if j<3 then Partial.rateExponent j else 7

private theorem middle_den (D j : ℕ) : denominator D (power j)=middleRate D j := by
  by_cases h : j<3 <;> simp [power,middleRate,Partial.stageRate,h]

private def suffix (j : ℕ) : List I := if j=0 then [op .ceilDiv 8 14 15] else
  [op .div 11 1 15,op .add 11 11 13,op .clog 11 11 0,op .pred 11 11 0,lit 12 8,op .div 11 11 12,
   op .powTwo 11 11 0,op .mul 11 11 11,op .ceilDiv 11 15 11,op .ceilDiv 8 14 11]

private theorem append_run {r : ℕ} (ps qs : List (ParameterProgram.Instruction r)) (a : Values r) :
    ParameterProgram.run a (ps++qs)=ParameterProgram.run (ParameterProgram.run a ps) qs := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => exact ih _

private theorem append_safe {r : ℕ} (ps qs : List (ParameterProgram.Instruction r)) (a : Values r) (u : ℕ)
    (hp : Safe u a ps) (hq : Safe u (ParameterProgram.run a ps) qs) : Safe u a (ps++qs) := by
  induction ps generalizing a with
  | nil => exact hq
  | cons p ps ih => exact ⟨hp.1,ih _ hp.2 hq⟩

private theorem saved (n D q M : ℕ) :
    let b := ParameterProgram.run (entry n D q M) (program false 0)
    b 1=D ∧ b 13=1 ∧ b 14=2*n ∧ b 15=L n := by
  refine ⟨rfl,rfl,?_,rfl⟩
  exact (two_mul n).symm

private theorem low_spec (j n D q M : ℕ) :
    StageParametersMachine.BankOutputs false n D q M (trials n (lowRate D (L n) j))
      (ParameterProgram.run (entry n D q M) (program false 0 ++ suffix j)) := by
  rw [append_run]
  let b := ParameterProgram.run (entry n D q M) (program false 0)
  have h := StageParametersMachine.outputs false n D q M 0
  obtain ⟨h1,h13,h14,h15⟩ := saved n D q M
  change StageParametersMachine.BankOutputs _ _ _ _ _ _ (ParameterProgram.run b _) 
  by_cases zero : j=0 <;> constructor <;>
    simp (config := {decide := true}) only [suffix,zero, ↓reduceIte,ParameterProgram.run,ParameterProgram.Instruction.update,
      ParameterProgram.Instruction.output,lit,op,StageArithmetic.Operator.value,lowRate,b,h1,h13,h14,h15,
      StageParametersMachine.floor_log,lowScale,lastRate,trials,pow_two] <;>
    first | exact h.t | exact h.threshold | exact h.masks | exact h.screen | exact h.quota | exact h.cap

def parameters (low : Bool) (j : ℕ) : Parameters false := by
  cases low with
  | false =>
    refine ⟨program false (power j),fun n D => trials n (rate false n D j),?_⟩
    intro n D q M
    simpa only [rate,Bool.false_eq_true,if_false,← middle_den,StageParametersMachine.witnessDraws] using
      StageParametersMachine.outputs false n D q M (power j)
  | true => exact ⟨program false 0 ++ suffix j,fun n D => trials n (rate true n D j),low_spec j⟩

theorem parameter_cost (low : Bool) (j : ℕ) : ∃ P : Polynomial ℕ, ∀ n D, D≤n →
    ParameterProgram.cost (entry n D 0 0) (parameters low j).instructions ≤ P.eval n := by
  let U : Polynomial ℕ := X+131072
  cases low with
  | false =>
    obtain ⟨P,hP⟩ := StageParametersMachine.uniform_cost false
    refine ⟨P.comp U,?_⟩; intro n D hd
    have he : power j≤98 := by unfold power; split <;> first | exact (Partial.rate_small _).trans (by decide) | decide
    rw [eval_comp]
    exact hP n D 0 0 (power j) (U.eval n) (by simp [U]) (hd.trans (by simp [U]))
      (Nat.zero_le _) (Nat.zero_le _) he (by simp [U])
  | true =>
    let ps := program false 0 ++ suffix j
    obtain ⟨P,hP⟩ := ParameterProgram.cost_polynomial (r:=16) ps.length
    refine ⟨P.comp U,?_⟩; intro n D hd
    rw [eval_comp]
    have un : n≤U.eval n := by simp [U]
    have big : 131072≤U.eval n := by simp [U]
    apply hP ps rfl (entry n D 0 0) (U.eval n)
    · intro i; simp only [entry]; split_ifs <;> omega
    · apply append_safe _ _ _ _ (StageParametersMachine.safe false n D 0 0 0 _ (hd.trans un) (by decide) big)
      have s := saved n D 0 0
      have scale : lowScale D (L n) ≤ U.eval n := by
        unfold lowScale; by_cases hD : D/L n=0
        · simp [hD]; omega
        · exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_le_self _ _)).trans
            ((Nat.pow_log_le_self 2 hD).trans ((Nat.div_le_self ..).trans (hd.trans un)))
      by_cases zero : j=0 <;>
        simp (config := {decide := true}) only [suffix,zero, ↓reduceIte,Safe,Special,ParameterProgram.Instruction.update,
          ParameterProgram.Instruction.output,lit,op,StageArithmetic.Operator.value,s.1,s.2.1,s.2.2.2,
          StageParametersMachine.floor_log,true_and,and_true]
      exact ⟨by omega,scale⟩

theorem witnesses (low : Bool) (j n D : ℕ) : (parameters low j).witnesses n D=trials n (rate low n D j) := by
  cases low <;> rfl

theorem stage_fuel (low : Bool) (j : ℕ) (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ n m D cap,
    m≤n^2 → D≤n → cap≤caps.eval n →
    StageCallMachine.WithParameters.budget false (parameters low j) n m D 0 0 cap≤P.eval n := by
  obtain ⟨F,arith⟩ := parameter_cost low j
  obtain ⟨P,price⟩ := ScreenTime.pair_dimension_bound false
  obtain ⟨U,limit⟩ := ScreenTime.stage_input caps
  refine ⟨63+F+P.comp U,?_⟩
  intro n m D cap hm hd hc
  let t := D/ordinaryDivisor
  have ht := (Nat.div_le_self D ordinaryDivisor).trans hd
  have dims := DrawWork.input_limits hd t (rate low n D j)
  have stage := limit n
  have full := price (U.eval n) n m D (maskDraws n D t) flagDraws (trials n (rate low n D j)) t t cap
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have arithCost := arith n D hd
  simp only [StageCallMachine.WithParameters.budget,witnesses,StageParametersMachine.rowThreshold,
    StageParametersMachine.maskThreshold,StageParametersMachine.screenDraws,Bool.false_eq_true,if_false,
    eval_add,eval_ofNat,eval_comp]
  exact Nat.add_le_add (Nat.add_le_add_left arithCost _) full

open Incidences FiniteProgram
open OrdinarySequenceMachine (pad)

abbrev code (low : Bool) (j : ℕ) := StageCallMachine.WithParameters.code false (parameters low j)

def result (low : Bool) (j : ℕ) (a : Incidences.Array G) (hw : 0<a.width) (hn : 0<n)
    (U : Restricted a.allSlots) (cap i : ℕ) (h : Hidden G) (tape : ℕ → Fin 2) :=
  StageCallMachine.WithParameters.result false (parameters low j) a U.val U.property hw (pad a hw hn) 0 0 cap i h tape

theorem source_eq (low : Bool) (j : ℕ) (a : Incidences.Array G) (hw : 0<a.width) (hn : 0<n)
    (U : Restricted a.allSlots) :
    StageCallMachine.WithParameters.source false (parameters low j) a U.val U.property hw (pad a hw hn) 0 0 =
      rateStages a hw hn (rate low n a.width) j U := by
  simp only [StageCallMachine.WithParameters.source,witnesses,rateStages,FirstWitnessMachine.call,
    StageParametersMachine.rowThreshold,StageParametersMachine.maskThreshold,StageParametersMachine.screenDraws,
    Bool.false_eq_true,if_false]

private theorem call_cap (params : Parameters false) (a : Incidences.Array G) (hw : 0<a.width) (hn : 0<n)
    (U : Restricted a.allSlots) (cap i : ℕ) (h : Hidden G) (tape : ℕ → Fin 2) (hm : a.edges.length≤n^2)
    (hd : a.width≤n) (count : params.witnesses n a.width≤DrawWork.sampleLimit n) :
    (StageCallMachine.WithParameters.result false params a U.val U.property hw (pad a hw hn) 0 0 cap i h tape).cap≤
      cap+(3*n^2+2)*DrawWork.sampleLimit n := by
  simp only [StageCallMachine.WithParameters.result,StageParametersMachine.rowThreshold,StageParametersMachine.maskThreshold,
    StageParametersMachine.screenDraws,Bool.false_eq_true,if_false]
  let t := a.width/ordinaryDivisor
  have d := DrawWork.input_limits hd t 1
  exact StageCallMachine.ordinary_trace_cap a U.val U.property hw (pad a hw hn) (maskDraws n a.width t)
    flagDraws (params.witnesses n a.width) t t _ cap i h tape hm d.2.2.1 d.2.2.2.2.2 count

theorem cap_bound (low : Bool) (j : ℕ) (a : Incidences.Array G) (hw : 0<a.width) (hn : 0<n) (U : Restricted a.allSlots)
    (cap i : ℕ) (h : Hidden G) (tape : ℕ → Fin 2) (hm : a.edges.length≤n^2) (hd : a.width≤n) :
    (result low j a hw hn U cap i h tape).cap≤cap+(3*n^2+2)*DrawWork.sampleLimit n :=
  call_cap (parameters low j) a hw hn U cap i h tape hm hd
    ((witnesses low j n a.width).le.trans (DrawWork.input_limits hd (a.width/ordinaryDivisor) (rate low n a.width j)).2.2.2.1)

/-- The machine executes the actual rate-selected call against the supplied
live mask. The specification allows arbitrary rescue and success continuations. -/
theorem stage_exec (low : Bool) (j : ℕ) (a : Incidences.Array G) (hw : 0<a.width) (hn : 0<n)
    (U : Restricted a.allSlots) (cap i asks : ℕ) (h : Hidden G) (bits : ℕ → Bool)
    (s : Store 73) (hs : StageCallMachine.Inputs a U.val 0 0 cap s) :
    let v := result low j a hw hn U cap i h (SamplerWork.coinTape bits)
    CallTrace.Traces (rateStages a hw hn (rate low n a.width) j U) h bits cap i v ∧ i≤v.next ∧
      ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits)
        0 1 13 (code low j) s i asks out v.next (asks+v.queries) c ∧
        c≤StageCallMachine.WithParameters.budget false (parameters low j) n a.edges.length a.width 0 0 cap ∧
        out 1=Data.unary v.cap ∧ out 2=Data.bit v.value.isSome ∧
        ∀ x, v.value=some x → out 0=SearchPassMachine.encode a x := by
  rw [← source_eq]
  exact StageCallMachine.WithParameters.block_exec false (parameters low j) a U.val U.property hw (pad a hw hn) 0 0 cap i asks h bits s hs

end OptimalSorting.HighProbability.StageMachine
