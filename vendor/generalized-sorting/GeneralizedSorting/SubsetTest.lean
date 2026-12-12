import GeneralizedSorting.PublicConsistency
import GeneralizedSorting.RowErrors
import Mathlib.Data.Finset.Sort

/-! Freeze an arbitrary public index subset and run the checked test on its
explicit sorted enumeration. Empty subsets return immediately.
-/

namespace GeneralizedSorting

open Finset

def subsetIndex {m : ℕ} (S : Finset (Fin m)) : Fin S.card → Fin m :=
  S.orderEmbOfFin rfl

theorem subsetIndex_mem {m : ℕ} (S : Finset (Fin m)) (i : Fin S.card) : subsetIndex S i ∈ S :=
  S.orderEmbOfFin_mem rfl i

theorem subsetIndex_injective {m : ℕ} (S : Finset (Fin m)) : Function.Injective (subsetIndex S) :=
  (S.orderEmbOfFin rfl).injective

theorem subsetIndex_surjective {m : ℕ} (S : Finset (Fin m)) {i : Fin m} (hi : i ∈ S) :
    ∃ j, subsetIndex S j = i := by
  obtain ⟨j, hj⟩ := (S.orderIsoOfFin rfl).surjective ⟨i, hi⟩
  exact ⟨j, congrArg Subtype.val hj⟩

def subsetTestProgram {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (Q : Finset (Fin N × Fin N)) (S : Finset (Fin m))
    (R confidence : ℕ) : QueryProgram G (TestOutput N m) :=
  if hs : 0 < S.card then
    (frozenTestProgram (fun i => edgeAt (subsetIndex S i))
      (fun i => prediction (subsetIndex S i)) Q R confidence ⟨0, hs⟩).map
      (fun output => (output.1, output.2.map (subsetIndex S)))
  else .ret (Q, none)

theorem subsetTestProgram_queries {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (Q : Finset (Fin N × Fin N)) (S : Finset (Fin m))
    (R confidence : ℕ) :
    (subsetTestProgram edgeAt prediction Q S R confidence).queryCount ≤ R * Nat.clog 2 confidence := by
  unfold subsetTestProgram
  split_ifs with hs
  · exact (QueryProgram.map_queries_le _ _).trans (frozenTestProgram_queries _ _ _ _ _ _)
  · simp [QueryProgram.queryCount]

theorem subsetTestProgram_bits {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (Q : Finset (Fin N × Fin N)) (S : Finset (Fin m))
    (R confidence : ℕ) :
    (subsetTestProgram edgeAt prediction Q S R confidence).bitCount ≤
      R * Nat.clog 2 confidence * (Nat.clog 2 R * m) := by
  unfold subsetTestProgram
  split_ifs with hs
  · apply (QueryProgram.map_bits_le _ _).trans
    apply (frozenTestProgram_bits _ _ _ _ _ _).trans
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    exact (rejectionBits_le S.card).trans (by simpa using S.card_le_univ)
  · simp [QueryProgram.bitCount]

theorem subset_inversion_card {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (oracle : Query G → Bool) (S : Finset (Fin m)) :
    (inversionIndices (fun i => edgeAt (subsetIndex S i))
      (fun i => prediction (subsetIndex S i)) oracle).card =
      (disagreements S prediction (fun i => oracle (edgeAt i))).card := by
  apply card_bij (fun i _ => subsetIndex S i)
  · intro i hi
    simp only [inversionIndices, mem_filter, mem_univ, true_and] at hi
    exact mem_filter.mpr ⟨subsetIndex_mem S i, Ne.symm hi⟩
  · intro i _ j _ hij
    exact subsetIndex_injective S hij
  · intro i hi
    obtain ⟨j, hj⟩ := subsetIndex_surjective S (mem_filter.mp hi).1
    refine ⟨j, ?_, hj⟩
    simp [inversionIndices, hj, Ne.symm (mem_filter.mp hi).2]

theorem subsetTestProgram_miss {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (oracle : Query G → Bool) (Q : Finset (Fin N × Fin N))
    (S : Finset (Fin m)) (R confidence : ℕ) (hR : 0 < R) (hc : 0 < confidence)
    (hS : 0 < S.card)
    (hdensity : 2 * S.card ≤ R * (disagreements S prediction (fun i => oracle (edgeAt i))).card) :
    eventProbability ((subsetTestProgram edgeAt prediction Q S R confidence).law oracle)
      (cleanTestEvent N m) ≤ (confidence : ℝ)⁻¹ := by
  letI : NeZero S.card := ⟨Nat.ne_of_gt hS⟩
  have hsR : (0 : ℝ) < S.card := by exact_mod_cast hS
  have hdR : 2 * (S.card : ℝ) ≤ (R : ℝ) * (disagreements S prediction (fun i => oracle (edgeAt i))).card := by
    exact_mod_cast hdensity
  have hd : 2 ≤ (R : ℝ) * eventProbability (PMF.uniformOfFintype (Fin S.card))
      (inversionIndices (fun i => edgeAt (subsetIndex S i))
        (fun i => prediction (subsetIndex S i)) oracle) := by
    rw [eventProbability_uniform, Fintype.card_fin, subset_inversion_card, ← mul_div_assoc]
    exact (le_div_iff₀ hsR).mpr hdR
  have ht := frozenTestProgram_miss (fun i => edgeAt (subsetIndex S i))
    (fun i => prediction (subsetIndex S i)) oracle Q R confidence ⟨0, hS⟩ hR hc hd
  unfold subsetTestProgram
  rw [dif_pos hS, QueryProgram.law_map, eventProbability, finiteExpect_map]
  simpa [eventProbability, cleanTestEvent] using ht

end GeneralizedSorting
