import OptimalSorting.HighProbabilityBits
import OptimalSorting.SamplerWork

namespace OptimalSorting.HighProbability
open Model DrawWork FairCompiler GeneralizedSorting SamplerWork UniformDrawMachine Polynomial
variable {n : ℕ} {G : Graph n}

/-- The integer-draw instructions use the existing bounded-word sampler. The
sampling field charges its weighted instruction budget on every visit. -/
def sampledSort (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :=
  if largeInput n then execute h bits (fallback G) (ideal G) (n+32) i
  else ⟨run h bits (fallback G) i,0⟩

theorem sampled_sort_eq (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    (sampledSort h bits i).result = run h bits (sorter G) i := by
  unfold sampledSort sorter
  split
  · exact execute_eq ..
  · rfl

theorem sampling_bit_time : ∃ P : Polynomial ℕ, ∀ (n : ℕ) (G : Graph n) (h : Hidden G) bits i,
    (sampledSort h bits i).sampling ≤ P.eval n := by
  obtain ⟨D,hD⟩ := polynomial_draws
  let T := X+32+D
  let b := T*((44*D^2+87*D+90)+4)+3
  let W := 7*b*(D+T+7*b+C draw.codeSize+30)
  refine ⟨D*W,?_⟩
  intro n G h bits i
  unfold sampledSort; split
  next big =>
    have hw : work (ideal G) ≤ D.eval n := (ideal_draws G (by have := big.1; omega)).trans_eq (hD n)
    have ht : T.eval n = n+32+D.eval n := by simp [T]
    apply (execute_bound h bits (fallback G) (ideal G) (D.eval n) (T.eval n) (n+32) i hw (by omega)).trans
    rw [eval_mul]
    apply Nat.mul_le_mul hw
    unfold weightedBound budget trialBound
    simp [W,b]
  next => exact Nat.zero_le _

end OptimalSorting.HighProbability
