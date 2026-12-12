import OptimalSorting.ParameterProgramTime
import OptimalSorting.PairWitnessRefinement

namespace OptimalSorting.StageParametersMachine
open GeneralizedSorting.Machine ParameterProgram PairParameters

private abbrev I := Instruction 16
private def lit (d : Fin 16) (k : ℕ) : I := ⟨.literal k,d,0,0⟩
private def op (f : StageArithmetic.Operator) (d x y : Fin 16) : I := ⟨f,d,x,y⟩

/-- Bank inputs 0--3 contain n, D, q, M. Bank outputs 4--10 contain
t, the mask threshold, mask draws, actual screen length, witness draws,
the row quota, and the selection cap, respectively. -/
def program (seed : Bool) (e : ℕ) : List I :=
  let init := [lit 13 1,lit 11 2,op .add 14 0 0,op .add 15 0 11,op .clog 15 15 0]
  let thresholds := if seed then
    [lit 11 128,op .mul 11 11 2,op .div 4 1 11,lit 11 256,op .mul 11 11 3,op .div 5 1 11]
    else [lit 11 16,op .powTwo 11 11 0,op .div 4 1 11,op .div 5 1 11]
  let common := [op .add 9 4 4,op .add 12 4 13,op .ceilDiv 10 14 12,
    lit 11 2240,op .mul 11 11 1,op .mul 11 11 15,op .ceilDiv 6 11 5]
  let draws := if seed then
    [lit 11 512,op .mul 11 11 11,lit 12 32,op .mul 11 12 11,lit 12 28,op .mul 11 11 12,
     op .mul 12 3 3,op .mul 11 11 12,op .mul 11 11 15,op .add 7 11 13,op .add 8 0 0]
    else
    [lit 11 17,op .powTwo 11 11 0,lit 12 64,op .mul 11 12 11,lit 12 96,op .mul 11 12 11,lit 12 80,op .mul 7 12 11,
     op .add 11 1 13,op .clog 11 11 0,op .pred 11 11 0,lit 12 e,op .mul 11 12 11,lit 12 98,op .div 11 11 12,
     op .powTwo 11 11 0,op .ceilDiv 8 14 11]
  init ++ thresholds ++ common ++ draws

def entry (n D q M : ℕ) : Values 16 := fun j =>
  if j=0 then n else if j=1 then D else if j=2 then q else if j=3 then M else 0

def rowThreshold (seed : Bool) (D q : ℕ) := if seed then D/(128*q) else D/ordinaryDivisor
def maskThreshold (seed : Bool) (D M : ℕ) := if seed then seedQuota D M else D/ordinaryDivisor
def screenDraws (seed : Bool) (n M : ℕ) := if seed then seedDraws n M else flagDraws
def witnessDraws (seed : Bool) (n D e : ℕ) := if seed then 2*n else trials n (denominator D e)

structure BankOutputs (seed : Bool) (n D q M N : ℕ) (a : Values 16) : Prop where
  t : a 4 = rowThreshold seed D q
  threshold : a 5 = maskThreshold seed D M
  masks : a 6 = maskDraws n D (maskThreshold seed D M)
  screen : a 7 = FirstWitnessMachine.length seed (screenDraws seed n M)
  witnesses : a 8 = N
  quota : a 9 = 2*rowThreshold seed D q
  cap : a 10 = (2*n) ⌈/⌉ (rowThreshold seed D q+1)

abbrev Outputs (seed : Bool) (n D q M e : ℕ) :=
  BankOutputs seed n D q M (witnessDraws seed n D e)

theorem floor_log (D : ℕ) : Nat.clog 2 (D+1)-1 = Nat.log 2 D := by
  cases D with
  | zero => simp
  | succ d =>
    have hlow := (Nat.lt_clog_iff_pow_lt (b:=2) (by decide)).mpr (Nat.lt_succ_of_le (Nat.pow_log_le_self 2 (Nat.succ_ne_zero d)))
    have hhi := (Nat.clog_le_iff_le_pow (b:=2) (by decide)).mpr (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (b:=2) (by decide) (d+1)))
    simp only [Nat.succ_eq_add_one] at hlow hhi ⊢
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem outputs (seed : Bool) (n D q M e : ℕ) : Outputs seed n D q M e (run (entry n D q M) (program seed e)) := by
  cases seed <;> constructor <;>
    simp (config := { decide := true }) only [List.cons_append,List.nil_append,program,ParameterProgram.run,Instruction.update,Instruction.output,entry,lit,op,StageArithmetic.Operator.value,
      rowThreshold,maskThreshold,screenDraws,witnessDraws,maskDraws,seedDraws,seedQuota,ordinaryDivisor,flagDraws,
      Phases.L,denominator,trials,FirstWitnessMachine.length, ↓reduceIte] <;>
    first | rfl | (simp only [floor_log,pow_two,two_mul] <;> ac_rfl)

set_option maxRecDepth 10000 in
theorem safe (seed : Bool) (n D q M e u : ℕ) (hD : D≤u) (he : e≤98) (hu : 131072≤u) :
    Safe u (entry n D q M) (program seed e) := by
  have hd : 2^(e*Nat.log 2 D / 98)≤u := by
    by_cases hz : D=0
    · subst D; simpa using (show 1≤u by omega)
    · apply (Nat.pow_le_pow_right (by decide : 0<2) _).trans ((Nat.pow_log_le_self 2 hz).trans hD)
      have hh := Nat.mul_le_mul_right (Nat.log 2 D) he
      omega
  cases seed <;>
    simp (config := { decide := true }) only [List.cons_append,List.nil_append,program,Safe,Special,
      Instruction.update,Instruction.output,entry,lit,op,StageArithmetic.Operator.value, ↓reduceIte, true_and,and_true,floor_log] <;>
    norm_num at * <;> omega

theorem uniform_cost (seed : Bool) : ∃ P : Polynomial ℕ, ∀ n D q M e u,
    n≤u → D≤u → q≤u → M≤u → e≤98 → 131072≤u → cost (entry n D q M) (program seed e) ≤ P.eval u := by
  obtain ⟨P,hP⟩ := cost_polynomial (r:=16) (program seed 0).length
  refine ⟨P,?_⟩
  intro n D q M e u hn hD hq hM he hu
  apply hP _ (by cases seed <;> rfl) _ _ _ (safe seed n D q M e u hD he hu)
  intro j
  simp only [entry]
  split_ifs <;> omega

theorem code_exec (seed : Bool) (n D q M e : ℕ) (s : Store 46) (hs : Represents s (entry n D q M)) :
    ∃ t c, Exec (code (program seed e)) s t c ∧ c≤cost (entry n D q M) (program seed e) ∧
      Represents t (run (entry n D q M) (program seed e)) := ParameterProgram.code_exec (r:=16) (program seed e) (entry n D q M) s hs 

end OptimalSorting.StageParametersMachine
