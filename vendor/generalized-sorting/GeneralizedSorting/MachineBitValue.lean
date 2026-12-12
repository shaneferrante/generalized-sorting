import GeneralizedSorting.MachineArithmetic
import GeneralizedSorting.FairBits

namespace GeneralizedSorting.Machine
open scoped BigOperators

/-- The first bit has place value one, matching drawBits/binaryValue. -/
def bitListValue : List (Fin 2) → ℕ
  | [] => 0
  | b :: bs => b.val + 2 * bitListValue bs

theorem bitListValue_lt (bs : List (Fin 2)) : bitListValue bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitListValue]
  | cons b bs ih =>
    have hb := b.isLt
    simp only [bitListValue, List.length_cons, pow_succ]
    omega

theorem bitListValue_ofFn {bits : ℕ} (digits : Fin bits → Fin 2) :
    bitListValue (List.ofFn digits) = (binaryValue digits).val := by
  rw [binaryValue_formula]
  induction bits with
  | zero => simp [bitListValue]
  | succ bits ih =>
    rw [List.ofFn_succ, bitListValue, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ, pow_succ]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

end GeneralizedSorting.Machine
