import GeneralizedSorting.BucketQueryBound
import GeneralizedSorting.GraphPrediction

/-! Simplified one-round query scales. The learner and the sum of all actual
bucket calls both fit O_C(N³/m log²(N+1)); constants and premises are explicit.
This is a numerical component, not yet a composed Reduce implementation.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

theorem degreeIndices_card_le {N : ℕ} (hn : 0 < N) :
    (degreeIndices N).card ≤ 3 * Nat.clog 2 (N + 1) := by
  have hL : 0 < Nat.clog 2 (N + 1) := Nat.clog_pos (by decide) (by omega)
  have hp := Nat.le_pow_clog (by decide : 1 < 2) (N + 1)
  have hclog : Nat.clog 2 (2 * N) ≤ Nat.clog 2 (N + 1) + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [pow_succ]
    omega
  simp only [degreeIndices, card_range]
  omega

theorem vertices_le_cubic_ratio {N : ℕ} (P : Finset (Fin N × Fin N)) (hm : 0 < P.card) :
    (N : ℝ) ≤ (N : ℝ) ^ 3 / P.card := by
  have hmR : (0 : ℝ) < P.card := by exact_mod_cast hm
  have hcard : (P.card : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast arcSet_card_le_square P
  apply (le_div_iff₀ hmR).mpr
  nlinarith [mul_le_mul_of_nonneg_left hcard (show (0 : ℝ) ≤ N by positivity)]

theorem bucket_query_scale_le {N : ℕ} (P : Finset (Fin N × Fin N))
    (C : ℕ) (hn : 0 < N) (hm : 0 < P.card) :
    (2 ^ 24 * (N : ℝ) ^ 3 / P.card + 16 * N * (degreeIndices N).card) *
        (2 * (C + 3) * (Nat.clog 2 (N + 1) : ℝ) + 1) ≤
      (2 ^ 24 + 48) * (2 * C + 7) * ((N : ℝ) ^ 3 / P.card) *
        (Nat.clog 2 (N + 1) : ℝ) ^ 2 := by
  let X : ℝ := (N : ℝ) ^ 3 / P.card
  let L : ℝ := Nat.clog 2 (N + 1)
  have hL : 1 ≤ L := by
    have h := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < N + 1)
    dsimp [L]; exact_mod_cast h
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hN : (N : ℝ) ≤ X := vertices_le_cubic_ratio P hm
  have hK : ((degreeIndices N).card : ℝ) ≤ 3 * L := by
    dsimp [L]; exact_mod_cast degreeIndices_card_le hn
  have hNK : (N : ℝ) * (degreeIndices N).card ≤ X * (3 * L) :=
    mul_le_mul hN hK (by positivity) hX
  have hA : 2 ^ 24 * (N : ℝ) ^ 3 / P.card + 16 * N * (degreeIndices N).card ≤
      (2 ^ 24 + 48) * X * L := by
    have he : 2 ^ 24 * (N : ℝ) ^ 3 / P.card = 2 ^ 24 * X := by dsimp [X]; ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hL hX]
  have hB : 2 * ((C : ℝ) + 3) * L + 1 ≤ (2 * C + 7) * L := by nlinarith
  have hm := mul_le_mul hA hB (by positivity) (by positivity)
  convert hm using 1; dsimp [L]; ring

theorem global_bucket_queries_simple {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (Q : ℕ → ℕ → Finset (Fin N × Fin N)) (C : ℕ) (hn : 0 < N) (hm : 0 < entry.arcs.card) :
    (∑ i ∈ degreeIndices N, ∑ j ∈ degreeIndices N,
      ((degreeProcessBucket entry (edgeBucket entry.arcs i j) (Q i j) i j ((N + 1) ^ C)).queryCount : ℝ)) ≤
      (2 ^ 24 + 48) * (2 * C + 7) * ((N : ℝ) ^ 3 / entry.arcs.card) *
        (Nat.clog 2 (N + 1) : ℝ) ^ 2 := by
  exact (global_bucket_queries entry Q C hn hm).trans (bucket_query_scale_le entry.arcs C hn hm)

theorem learnerParameter_upper {N : ℕ} (P : Finset (Fin N × Fin N)) (hm : 0 < P.card) :
    (learnerParameter N P.card : ℝ) ≤ (2 ^ 25 + 1) * (N : ℝ) ^ 2 / P.card := by
  have hmR : (0 : ℝ) < P.card := by exact_mod_cast hm
  have hcard : (P.card : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast arcSet_card_le_square P
  have hceil : learnerParameter N P.card = ⌈(2 ^ 25 * (N : ℝ) ^ 2) / P.card⌉₊ := by
    rw [show 2 ^ 25 * (N : ℝ) ^ 2 = ((2 ^ 25 * N ^ 2 : ℕ) : ℝ) by norm_cast,
      nat_ceil_real_div _ _ hm]
    rfl
  rw [hceil]
  have hc := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 ^ 25 * (N : ℝ) ^ 2 / P.card by positivity)).le
  have hratio : (1 : ℝ) ≤ (N : ℝ) ^ 2 / P.card := (le_div_iff₀ hmR).mpr (by simpa using hcard)
  have he : (2 ^ 25 + 1) * (N : ℝ) ^ 2 / P.card =
      2 ^ 25 * (N : ℝ) ^ 2 / P.card + (N : ℝ) ^ 2 / P.card := by ring
  rw [he]
  linarith

theorem graphPredictProgram_round_queries {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (Q : Finset (Fin N × Fin N)) (C : ℕ) (hn : 0 < N) (hm : 0 < entry.arcs.card) :
    ((graphPredictProgram entry (learnerParameter N entry.arcs.card) ((N + 1) ^ C) Q).queryCount : ℝ) ≤
      60 * (C + 6) * (2 ^ 25 + 1) * ((N : ℝ) ^ 3 / entry.arcs.card) *
        (Nat.clog 2 (N + 1) : ℝ) ^ 2 := by
  have hq : ((graphPredictProgram entry (learnerParameter N entry.arcs.card) ((N + 1) ^ C) Q).queryCount : ℝ) ≤
      60 * (C + 6) * N * (learnerParameter N entry.arcs.card : ℝ) * (Nat.clog 2 (N + 1) : ℝ) ^ 2 := by
    exact_mod_cast graphPredictProgram_queries entry (learnerParameter N entry.arcs.card) C hn
      (learnerParameter_positive N entry.arcs.card hn hm) Q
  have hm := mul_le_mul_of_nonneg_left (learnerParameter_upper entry.arcs hm)
    (show (0 : ℝ) ≤ 60 * (C + 6) * N * (Nat.clog 2 (N + 1) : ℝ) ^ 2 by positivity)
  apply hq.trans
  convert hm using 1 <;> ring

end GeneralizedSorting
