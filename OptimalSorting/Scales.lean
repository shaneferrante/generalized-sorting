import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace OptimalSorting.Dense

def B (r : ℕ) := 2^r
def Q (r : ℕ) := 2^(B r)

theorem Q_succ (r : ℕ) : Q (r+1) = Q r * Q r := by
  simp [Q, B, pow_succ, Nat.mul_two, pow_add]

end OptimalSorting.Dense
