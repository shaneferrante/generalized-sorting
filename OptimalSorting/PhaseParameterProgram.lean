import OptimalSorting.DenseParametersMachine

namespace OptimalSorting.PhaseParameterProgram
open GeneralizedSorting.Machine ParameterProgram StageArithmetic Phases Dense DenseBlock Polynomial
open DenseParametersMachine (I op lit entry floorLog)

/-- Construct the fixed dense cutoff factor from the constants in the estimates. -/
def constants : List I :=
  [lit 4 1,lit 5 2,lit 6 16,op .powTwo 7 6 0,lit 8 294,lit 9 1400,op .mul 8 8 9,op .mul 8 8 7,
   op .add 8 4 8,lit 9 7,op .mul 8 9 8,lit 9 32,op .powTwo 9 9 0,op .add 10 4 9,op .mul 10 10 8,
   lit 11 1025,op .add 11 11 9,op .add 11 11 10,lit 10 14,op .mul 11 10 11,op .mul 10 5 9,op .add 11 10 11,
   lit 10 42,op .powTwo 10 10 0,lit 12 8,op .mul 10 12 10,op .mul 10 10 11,op .add 10 6 10,
   op .mul 12 10 10,op .mul 13 12 12,op .mul 13 13 13,op .mul 14 13 13,op .mul 14 14 14,op .mul 14 14 13,
   op .mul 15 14 12]

set_option maxRecDepth 10000 in
theorem constant_value : ParameterProgram.run (entry 0 0) constants 15=denseThreshold := by decide

/-- Slot 1 contains the constant from the preceding computation. Return the
dense and finishing cutoffs and the two prescribed numbers of iterations. -/
def program : List I :=
  [lit 4 1,lit 5 2,op .add 6 0 5,op .clog 6 6 0] ++ floorLog 7 6 ++ floorLog 8 7 ++
  [op .powTwo 9 8 0,op .add 10 6 6,op .ceilDiv 10 10 9,op .add 11 5 6,op .mul 12 11 11,
   op .mul 12 12 11,op .clog 12 12 0,lit 13 32,op .powTwo 13 13 0,op .mul 13 13 6,op .mul 14 6 6,
   op .mul 15 14 14,op .mul 15 15 14,op .mul 15 1 15]

set_option maxRecDepth 15000 in
theorem outputs (n : ℕ) :
    let a := ParameterProgram.run (entry n denseThreshold) program
    a 15=denseThreshold*(L n)^6 ∧ a 10=denseCount (L n) ∧ a 13=2^32*L n ∧ a 12=finishCount (L n) := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp (config := {decide := true}) only [program,ParameterProgram.run,floorLog,List.cons_append,List.nil_append,Instruction.update,
      Instruction.output,op,lit,entry,Operator.value,StageParametersMachine.floor_log, ↓reduceIte,denseCount,finishCount,L,height,B] <;>
    ring_nf

set_option maxRecDepth 15000 in
theorem safe (n U : ℕ) (hn : 2≤n) (hU : 2^32+(n+2)≤U) : Safe U (entry n denseThreshold) program := by
  have hh := DrawWork.height_bound n hn
  dsimp only [B,height,L] at hh
  simp (config := {decide := true}) only [program,floorLog,List.cons_append,List.nil_append,Safe,Special,Instruction.update,
    Instruction.output,op,lit,entry,Operator.value,StageParametersMachine.floor_log, ↓reduceIte,true_and,and_true]
  omega

theorem cost_poly : ∃ P : Polynomial ℕ, ∀ n, 2≤n → cost (entry n denseThreshold) program≤P.eval n := by
  obtain ⟨P,hP⟩ := cost_polynomial (r:=16) program.length
  let U : Polynomial ℕ := C denseThreshold+C (2^32)+(X+2)
  refine ⟨P.comp U,?_⟩
  intro n hn; rw [eval_comp]
  have he : U.eval n=denseThreshold+2^32+(n+2) := by simp [U]
  apply hP _ rfl _ _ _ (safe n _ hn (by omega))
  intro j; unfold entry; split_ifs <;> omega

theorem dense_count (n : ℕ) : denseCount (L n)≤2*(n+2) :=
  (DrawWork.ceil_self ..).trans (Nat.mul_le_mul_left 2 (DrawWork.L_upper n))

theorem finish_count (n : ℕ) : finishCount (L n)≤(n+4)^3 := by
  unfold finishCount
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  exact (Nat.pow_le_pow_left (by have := DrawWork.L_upper n; omega : 2+L n≤n+4) 3).trans Nat.lt_two_pow_self.le

end OptimalSorting.PhaseParameterProgram
