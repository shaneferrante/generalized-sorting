import GeneralizedSorting.FrozenTestSemantics
import GeneralizedSorting.SubsetTest

namespace GeneralizedSorting.QueryRAM

/-- The learner uses the knowledge and disagreement flag, not the index value. -/
abbrev TestSummary (N : ℕ) := Finset (Fin N × Fin N) × Bool
def testSummary {N m : ℕ} (output : TestOutput N m) : TestSummary N := (output.1, output.2.isSome)

def subsetSpec {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : PairPrediction N) (oracle : Query G → Bool) (Q : Finset (Fin N × Fin N))
    (S : Finset (Fin m)) (R confidence : ℕ) : BitProgram (TestSummary N) :=
  if hs : 0 < S.card then
    (frozenSpec (fun i => edgeAt (subsetIndex S i)) prediction oracle Q R confidence ⟨0, hs⟩).map testSummary
  else .ret (Q, false)

theorem testSummary_map {N m k : ℕ} (f : Fin m → Fin k) (output : TestOutput N m) :
    testSummary (output.1, output.2.map f) = testSummary output := by
  simp [testSummary]

theorem subsetSpec_law {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : PairPrediction N) (oracle : Query G → Bool) (Q : Finset (Fin N × Fin N))
    (S : Finset (Fin m)) (R confidence : ℕ) :
    (subsetSpec edgeAt prediction oracle Q S R confidence).law =
      ((subsetTestProgram edgeAt (fun i => prediction (edgeAt i).tail (edgeAt i).head) Q S R confidence).law oracle).map testSummary := by
  unfold subsetSpec subsetTestProgram
  split_ifs with hs
  · rw [BitProgram.law_map, frozenSpec_law, QueryProgram.law_map, PMF.map_comp]
    congr 1
    funext output
    exact (testSummary_map (subsetIndex S) output).symm
  · simp [BitProgram.law, QueryProgram.law, PMF.pure_map, testSummary]

def subsetCoins {m : ℕ} (S : Finset (Fin m)) (R confidence : ℕ) : ℕ :=
  if 0 < S.card then Machine.testSampleBits S.card R confidence else 0

theorem subsetSpec_offset {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : PairPrediction N) (oracle : Query G → Bool) (Q : Finset (Fin N × Fin N))
    (S : Finset (Fin m)) (R confidence : ℕ) (tape : ℕ → Fin 2) (offset : ℕ) :
    ((subsetSpec edgeAt prediction oracle Q S R confidence).run tape offset).2 = offset + subsetCoins S R confidence := by
  unfold subsetSpec subsetCoins
  split_ifs <;> simp [BitProgram.run_map, frozenSpec_run, BitProgram.run]

theorem subsetSpec_bits {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : PairPrediction N) (oracle : Query G → Bool) (Q : Finset (Fin N × Fin N))
    (S : Finset (Fin m)) (R confidence : ℕ) :
    (subsetSpec edgeAt prediction oracle Q S R confidence).bitCount ≤ subsetCoins S R confidence := by
  unfold subsetSpec subsetCoins
  split_ifs
  · exact (BitProgram.map_bits_le _ _).trans (frozenSpec_bits _ _ _ _ _ _ _)
  · rfl

theorem subsetCoins_bound {m : ℕ} (S : Finset (Fin m)) (R confidence : ℕ) :
    subsetCoins S R confidence ≤ R ^ 2 * confidence * m := by
  have hm : S.card ≤ m := by simpa using S.card_le_univ
  unfold subsetCoins
  split_ifs
  · exact (Machine.testSampleBits_bound _ _ _).trans (Nat.mul_le_mul_left _ hm)
  · omega

end GeneralizedSorting.QueryRAM
