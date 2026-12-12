import OptimalSorting.DenseBlockRAM

namespace OptimalSorting.DenseParametersMachine
open Model Incidences Finset GeneralizedSorting.Machine ParameterProgram StageArithmetic Dense DenseBlock Phases Polynomial

abbrev I := Instruction 16
def lit (d : Fin 16) (k : ℕ) : I := ⟨.literal k,d,0,0⟩
def op (f : Operator) (d x y : Fin 16) : I := ⟨f,d,x,y⟩
def floorLog (d x : Fin 16) : List I := [op .add d x 4,op .clog d d 0,op .pred d d 0]
def program : List I :=
  [lit 4 1,lit 5 2,op .add 6 0 5,op .clog 6 6 0] ++ floorLog 7 6 ++ floorLog 8 7 ++
  [op .powTwo 9 8 0] ++ floorLog 10 1 ++
  [lit 11 42,op .div 10 10 11,op .add 10 10 4,op .powTwo 10 10 0,op .mul 12 10 10,op .mul 13 12 12,
   op .mul 13 13 12,op .mul 14 13 10,op .mul 15 14 14,op .mul 15 15 14,lit 11 32,op .powTwo 11 11 0,op .mul 15 11 15]

def entry (n D : ℕ) : Values 16 := fun j => if j=0 then n else if j=1 then D else 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem outputs (n D : ℕ) :
    let a := run (entry n D) program
    a 8=height (L n) ∧ a 9=B (height (L n)) ∧ a 14=unitScale D^7 ∧ a 15=cutFactor*unitScale D^21 := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp (config := {decide := true}) only [program,ParameterProgram.run,floorLog,List.cons_append,List.nil_append,Instruction.update,
    Instruction.output,op,lit,entry,Operator.value,StageParametersMachine.floor_log, ↓reduceIte,L,height,B,unitScale,cutFactor] <;> ring

theorem unit_le (n D : ℕ) (hd : D≤n) : unitScale D≤2*(n+1) := by
  unfold unitScale; rw [pow_succ,Nat.mul_comm]; apply Nat.mul_le_mul_left
  apply (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)).trans
  by_cases hz : D=0
  · simp [hz]
  · exact (Nat.pow_log_le_self 2 hz).trans (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem safe (n D U : ℕ) (hn : 2≤n) (hD : D≤n) (hU : 2^32+2*(n+2)≤U) : Safe U (entry n D) program := by
  have hB := DrawWork.height_bound n hn
  have hx := unit_le n D hD
  dsimp only [B,height,L] at hB
  unfold unitScale at hx
  simp (config := {decide := true}) only [program,floorLog,List.cons_append,List.nil_append,Safe,Special,Instruction.update,
    Instruction.output,op,lit,entry,Operator.value,StageParametersMachine.floor_log, ↓reduceIte,true_and,and_true]
  omega

theorem cost_poly : ∃ P : Polynomial ℕ, ∀ n D, 2≤n → D≤n → cost (entry n D) program≤P.eval n := by
  obtain ⟨P,hP⟩ := cost_polynomial (r:=16) program.length
  let U : Polynomial ℕ := C (2^32)+2*(X+2)
  refine ⟨P.comp U,?_⟩
  intro n D hn hD; rw [eval_comp]
  have he : U.eval n=2^32+2*(n+2) := by simp [U]
  apply hP _ rfl _ _ _ (safe n D _ hn hD he.ge)
  intro j; unfold entry; split_ifs <;> omega

end OptimalSorting.DenseParametersMachine
