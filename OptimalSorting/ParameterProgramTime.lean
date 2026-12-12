import OptimalSorting.ParameterProgram
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace OptimalSorting.ParameterProgram
open StageArithmetic Polynomial

/-- Literals and powers of two are the only instructions whose values do not
have a uniform quadratic bound in their two operands. -/
def Special : Operator → ℕ → ℕ → Prop
  | .literal k, _, u => k≤u
  | .powTwo, x, u => 2^x≤u
  | _, _, _ => True

def Safe {r : ℕ} (u : ℕ) (a : Values r) : List (Instruction r) → Prop
  | [] => True
  | p::ps => Special p.op (a p.lhs) u ∧ Safe u (p.update a) ps

private theorem value_le (op : Operator) {x y u : ℕ} (hx : x≤u) (hy : y≤u) (hs : Special op x u) :
    op.value x y ≤ (u+2)^2 := by
  have hu : u≤(u+2)^2 := by nlinarith
  cases op with
  | literal k => exact le_trans hs hu
  | powTwo => exact le_trans hs hu
  | pred => exact (Nat.sub_le ..).trans (hx.trans hu)
  | add =>
    apply (Nat.add_le_add hx hy).trans
    nlinarith
  | mul =>
    exact (Nat.mul_le_mul hx hy).trans (by nlinarith)
  | div => exact (Nat.div_le_self ..).trans (hx.trans hu)
  | ceilDiv =>
    rw [Operator.value,Nat.ceilDiv_eq_add_pred_div]
    exact (Nat.div_le_self ..).trans ((Nat.sub_le ..).trans ((Nat.add_le_add hx hy).trans (by nlinarith)))
  | clog => exact ((Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (Nat.lt_two_pow_self.le)).trans (hx.trans hu)

private noncomputable def growth : Polynomial ℕ := (X+2)^2
private noncomputable def instructionPrice : Polynomial ℕ :=
  let z := growth
  2*z+4*X+X*(4*X+8)+13*X+(4*X+13*(X+X))+14*X^2+19*X+X*(4*z+16)+109

private noncomputable def prices : ℕ → Polynomial ℕ
  | 0 => 1
  | k+1 => instructionPrice + (prices k).comp growth

private theorem safe_mono {r : ℕ} (ps : List (Instruction r)) (a : Values r) {u v : ℕ} (hu : u≤v) (h : Safe u a ps) : Safe v a ps := by
  induction ps generalizing a with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨?_,ih _ h.2⟩
    have h' := h.1
    cases hop : p.op <;> simp only [hop,Special] at h' ⊢ <;> first | trivial | exact h'.trans hu

theorem cost_polynomial {r : ℕ} (k : ℕ) : ∃ P : Polynomial ℕ, ∀ ps : List (Instruction r), ps.length=k →
    ∀ a u, (∀ j, a j≤u) → Safe u a ps → cost a ps ≤ P.eval u := by
  refine ⟨prices k,?_⟩
  intro ps hl; subst k
  induction ps with
  | nil => simp [cost,prices]
  | cons p ps ih =>
    intro a u ha h
    have hz := value_le p.op (ha p.lhs) (ha p.rhs) h.1
    have hu : u≤(u+2)^2 := by nlinarith
    have next (j) : p.update a j≤(u+2)^2 := by
      unfold Instruction.update; split
      · exact hz
      · exact (ha _).trans hu
    have htail := ih _ _ next (safe_mono ps _ hu h.2)
    have hp : 1+p.cost a ≤ instructionPrice.eval u := by
      simp only [Instruction.cost,Instruction.output,instructionPrice,growth,bound,eval_add,eval_mul,eval_X,eval_pow,eval_ofNat]
      have hh : bound (a p.lhs) (a p.rhs) (p.output a) ≤ bound u u ((u+2)^2) := by
        unfold bound
        dsimp only [Instruction.output]
        gcongr <;> apply ha
      unfold bound Instruction.output at hh
      omega
    simpa only [cost,List.length_cons,prices,eval_add,eval_comp,growth,eval_pow,eval_add,eval_X,eval_ofNat] using Nat.add_le_add hp htail

end OptimalSorting.ParameterProgram
