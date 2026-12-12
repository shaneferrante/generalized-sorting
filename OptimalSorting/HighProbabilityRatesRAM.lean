import OptimalSorting.HighProbabilityLowPredictor
import OptimalSorting.DenseParametersMachine

/-! Compute the two low-density witness counts, their mistake allowance,
and the validator sample count using the fixed register arithmetic machine. -/
namespace OptimalSorting.HighProbability.RatesMachine
open GeneralizedSorting Machine Polynomial ParameterProgram PairParameters Phases
open DenseParametersMachine (I op lit floorLog entry)

def lowProgram : List I :=
  [lit 4 1,lit 5 2,op .add 6 0 5,op .clog 6 6 0,op .div 7 1 6] ++ floorLog 7 7 ++
  [lit 5 8,op .div 7 7 5,op .powTwo 7 7 0,op .mul 8 7 7,op .ceilDiv 8 6 8,
   op .add 9 0 0,op .ceilDiv 10 9 6,op .ceilDiv 11 9 8,op .ceilDiv 12 6 7,
   lit 13 16,op .powTwo 13 13 0,lit 5 1400,op .mul 13 5 13,lit 5 268,op .mul 13 5 13,
   op .add 13 4 13,lit 5 256,op .mul 13 5 13,op .mul 13 13 0,op .mul 12 13 12]

theorem low_outputs (n D : ℕ) :
    let a := ParameterProgram.run (entry n D) lowProgram
    a 10 = trials n (lowRate D (L n) 0) ∧ a 11 = trials n (lowRate D (L n) 1) ∧ a 12 = lowAllowance n D := by
  constructor
  · simp (config := {decide := true}) only [lowProgram,ParameterProgram.run,floorLog,List.cons_append,List.nil_append,Instruction.update,
      Instruction.output,op,lit,entry,StageArithmetic.Operator.value, ↓reduceIte,trials,lowRate,L,two_mul]
  · constructor <;> simp (config := {decide := true}) only [lowProgram,ParameterProgram.run,floorLog,List.cons_append,List.nil_append,Instruction.update,
      Instruction.output,op,lit,entry,StageArithmetic.Operator.value, ↓reduceIte,trials,lowRate,lowAllowance,lastRate,
      lowScale,L,StageParametersMachine.floor_log,pow_two,two_mul]
    rfl

theorem low_cost : ∃ P : Polynomial ℕ, ∀ n D, D ≤ n → ParameterProgram.cost (entry n D) lowProgram ≤ P.eval n := by
  obtain ⟨P,hP⟩ := cost_polynomial (r:=16) lowProgram.length
  let U : Polynomial ℕ := X+65536
  refine ⟨P.comp U,?_⟩
  intro n D hD
  let l := L n
  have scale : 2^(Nat.log 2 (D/l)/8) ≤ n+1 := by
    by_cases hd : D/l = 0
    · simp [hd]
    · apply (Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_le_self _ _)).trans
      exact (Nat.pow_log_le_self 2 hd).trans ((Nat.div_le_self ..).trans (by omega))
  rw [eval_comp]
  apply hP _ rfl
  · intro j; simp only [U,eval_add,eval_X,entry]; split_ifs <;> omega
  · simp (config := {decide := true}) only [lowProgram,Safe,Special,floorLog,List.cons_append,List.nil_append,Instruction.update,
      Instruction.output,op,lit,entry,StageArithmetic.Operator.value, ↓reduceIte,StageParametersMachine.floor_log,true_and,and_true,
      U,eval_add,eval_X,eval_ofNat]
    change 2^(Nat.log 2 (D/Nat.clog 2 (n+2))/8) ≤ n+1 at scale
    norm_num at *
    omega

theorem low_exec : ∃ P : Polynomial ℕ, ∀ n D, D≤n → ∀ s : Store 46, Represents s (entry n D) →
    ∃ t c, Exec (ParameterProgram.code lowProgram) s t c ∧ c≤P.eval n ∧
      t (slot 10)=Data.unary (trials n (lowRate D (L n) 0)) ∧
      t (slot 11)=Data.unary (trials n (lowRate D (L n) 1)) ∧
      t (slot 12)=Data.unary (lowAllowance n D) := by
  obtain ⟨P,hP⟩ := low_cost
  refine ⟨P,?_⟩; intro n D hd s hs
  obtain ⟨t,c,he,hc,rep⟩ := ParameterProgram.code_exec lowProgram _ s hs
  have spec := low_outputs n D
  exact ⟨t,c,he,hc.trans (hP _ _ hd),(rep 10).trans (congrArg Data.unary spec.1),
    (rep 11).trans (congrArg Data.unary spec.2.1),(rep 12).trans (congrArg Data.unary spec.2.2)⟩

def validationProgram : List I := [lit 4 2,op .add 5 0 4,op .clog 5 5 0,lit 4 2240,
  op .mul 6 4 1,op .mul 6 6 5,op .ceilDiv 6 6 2]

def validationEntry (n m t : ℕ) : Values 16 := StageParametersMachine.entry n m t 0

theorem validation_exec : ∃ P : Polynomial ℕ, ∀ n m t, t≤m → m≤n^2 →
    ∀ s : Store 46, Represents s (validationEntry n m t) → ∃ z c,
      Exec (ParameterProgram.code validationProgram) s z c ∧ c≤P.eval n ∧ z (slot 6)=Data.unary (maskDraws n m t) := by
  obtain ⟨P,hP⟩ := cost_polynomial (r:=16) validationProgram.length
  let U : Polynomial ℕ := X+X^2+2240
  refine ⟨P.comp U,?_⟩
  intro n m t ht hm s hs
  obtain ⟨z,c,he,hc,rep⟩ := ParameterProgram.code_exec validationProgram _ s hs
  have price := hP _ rfl (validationEntry n m t) (U.eval n) (by
    intro j; simp only [validationEntry,StageParametersMachine.entry,U,eval_add,eval_pow,eval_X,eval_ofNat]; split_ifs <;> omega) (by
    simp [validationProgram,Safe,Special,lit,op,U])
  refine ⟨z,c,he,hc.trans (price.trans_eq (eval_comp ..).symm),(rep 6).trans ?_⟩
  rfl

end OptimalSorting.HighProbability.RatesMachine
