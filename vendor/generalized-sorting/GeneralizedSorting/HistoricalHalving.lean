import GeneralizedSorting.PeelingHistory
import GeneralizedSorting.IntegerThreshold

/-! The global discarded-history bound applies to any sequence of core phases,
with degree classes and thresholds fixed at entry. The explicit density premise
still needs the final stopping-threshold calculation.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

theorem historical_family_halving {N : ℕ} (s : Finset ℕ)
    (parts : ℕ → Finset (Fin N)) (history core : ℕ → ℕ → Finset (Fin N × Fin N))
    (m : ℝ) (hn : 0 < N) (hm : 0 < m)
    (hcount : (∑ i ∈ s, ((parts i).card : ℝ)) ≤ N)
    (hdegree : (∑ i ∈ s, (2 : ℝ) ^ i * (parts i).card) ≤ 4 * m)
    (hdense : 16 * (N : ℝ) * Real.sqrt ((s.card : ℝ) * N) ≤ m)
    (hsupport : ∀ i ∈ s, ∀ j ∈ s, ∀ e ∈ history i j,
      e.1 ∈ parts i ∧ e.2 ∈ parts j)
    (hist : ∀ i ∈ s, ∀ j ∈ s, PeelingHistory (history i j) (core i j)
      ⌈4 * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (2 ^ 25 * (N : ℝ) ^ 2 / m)⌉₊) :
    (∑ i ∈ s, ∑ j ∈ s, ((history i j).card : ℝ)) ≤ m / 2 := by
  have hnR : (0 : ℝ) < N := by exact_mod_cast hn
  have hr : (0 : ℝ) < 2 ^ 25 * (N : ℝ) ^ 2 / m := by positivity
  apply global_peeling_halving s (fun i => ((parts i).card : ℝ)) _ N m hnR hm
    (fun _ _ => by positivity) hcount hdegree hdense
  intro i hi j hj
  have hb := historical_bucket_size_bound (parts i) (parts j) (history i j) (core i j)
    (4 * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (2 ^ 25 * (N : ℝ) ^ 2 / m))
    (by positivity) (hist i hi j hj) (hsupport i hi j hj)
  convert hb using 1
  congr 2
  ring

theorem integer_historical_halving {N : ℕ} (P : Finset (Fin N × Fin N))
    (history core : ℕ → ℕ → Finset (Fin N × Fin N))
    (hsub : ∀ i ∈ degreeIndices N, ∀ j ∈ degreeIndices N,
      history i j ⊆ edgeBucket P i j)
    (hist : ∀ i ∈ degreeIndices N, ∀ j ∈ degreeIndices N,
      PeelingHistory (history i j) (core i j) (bucketThreshold N P.card i j))
    (hn : 0 < N) (hm : 0 < P.card)
    (hdense : 16 * (N : ℝ) * Real.sqrt (((degreeIndices N).card : ℝ) * N) ≤ P.card) :
    (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N, ((history i j).card : ℝ)) ≤
      (P.card : ℝ) / 2 := by
  apply historical_family_halving (degreeIndices N) (degreeBucket P) history core P.card hn
    (by exact_mod_cast hm)
  · exact_mod_cast sum_degreeBucket_card_le P (degreeIndices N)
  · exact_mod_cast sum_degreeBucket_weight_le P (degreeIndices N)
  · exact hdense
  · intro i hi j hj e he
    exact edgeBucket_support P i j (hsub i hi j hj he)
  · intro i hi j hj
    simpa only [bucketThreshold_eq_real N P.card i j hn hm] using hist i hi j hj

end GeneralizedSorting
