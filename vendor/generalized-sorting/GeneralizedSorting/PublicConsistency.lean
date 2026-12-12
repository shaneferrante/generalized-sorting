import GeneralizedSorting.FrozenTest

/-! Executable public consistency checking by a computed topological list.
This avoids enumerating compatible permutations when a total query program
must also define its response to inconsistent oracle branches.
-/

namespace GeneralizedSorting

def TopologicalCertificate {N : ℕ} (Q : Finset (Fin N × Fin N)) : Prop :=
  (topoList Q).Nodup ∧ (∀ v, v ∈ topoList Q) ∧ (topoList Q).length = N ∧
    ∀ e ∈ Q, (topoList Q).idxOf e.1 < (topoList Q).idxOf e.2

instance {N : ℕ} (Q : Finset (Fin N × Fin N)) : Decidable (TopologicalCertificate Q) :=
  inferInstanceAs (Decidable ((topoList Q).Nodup ∧ (∀ v, v ∈ topoList Q) ∧
    (topoList Q).length = N ∧ ∀ e ∈ Q, (topoList Q).idxOf e.1 < (topoList Q).idxOf e.2))

def certifiedRank {N : ℕ} (Q : Finset (Fin N × Fin N)) (h : TopologicalCertificate Q) :
    Equiv.Perm (Fin N) :=
  (h.1.getEquivOfForallMemList (topoList Q) h.2.1).symm.trans (finCongr h.2.2.1)

theorem topologicalCertificate_iff {N : ℕ} (Q : Finset (Fin N × Fin N)) :
    TopologicalCertificate Q ↔ Nonempty (Extension Q) := by
  constructor
  · intro hc
    refine ⟨⟨certifiedRank Q hc, ?_⟩⟩
    intro e he
    exact hc.2.2.2 e he
  · intro he
    exact ⟨topoList_nodup Q he, topoList_mem Q he, topoList_length Q he,
      fun _ h => topoList_order Q he h⟩

def checkedKnowledge {N : ℕ} (Q : Finset (Fin N × Fin N)) : Option (KnowledgeState N) :=
  if hc : TopologicalCertificate Q then some ⟨Q, (topologicalCertificate_iff Q).mp hc⟩ else none

theorem checkedKnowledge_valid {N : ℕ} (Q : Finset (Fin N × Fin N))
    (h : Nonempty (Extension Q)) : checkedKnowledge Q = some ⟨Q, h⟩ := by
  simp [checkedKnowledge, (topologicalCertificate_iff Q).mpr h]

theorem checkedKnowledge_none_iff {N : ℕ} (Q : Finset (Fin N × Fin N)) :
    checkedKnowledge Q = none ↔ ¬Nonempty (Extension Q) := by
  simp [checkedKnowledge, topologicalCertificate_iff]

def safePredictionProgram {N : ℕ} (Q : Finset (Fin N × Fin N)) (confidence : ℕ) :
    BitProgram (Option (PairPrediction N)) :=
  match checkedKnowledge Q with
  | none => .ret none
  | some s => (knowledgePredictionProgram s confidence).map some

theorem safePredictionProgram_valid {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (confidence : ℕ) :
    safePredictionProgram Q confidence = (zeroQueryPredictionProgram Q confidence).map some := by
  rw [safePredictionProgram, checkedKnowledge_valid Q inferInstance]
  rfl

theorem safePredictionProgram_bits {N : ℕ} (Q : Finset (Fin N × Fin N)) (confidence : ℕ) :
    (safePredictionProgram Q confidence).bitCount ≤ 1048576 * confidence * N ^ 15 := by
  unfold safePredictionProgram
  cases hk : checkedKnowledge Q with
  | none => simp [BitProgram.bitCount]
  | some s =>
    apply ((knowledgePredictionProgram s confidence).map_bits_le _).trans
    letI : Nonempty (Extension s.val) := s.property
    exact zeroQueryPredictionProgram_bits s.val confidence

theorem predictsBefore_known {N count : ℕ} {Q : Finset (Fin N × Fin N)}
    (samples : Fin count → Extension Q) (hc : 0 < count) {u v : Fin N}
    (huv : (u, v) ∈ Q) : predictsBefore samples u v = true := by
  have he : ∀ i, (samples i).val u < (samples i).val v := fun i => (samples i).property _ huv
  have hne : u ≠ v := by
    intro h
    subst v
    exact (lt_irrefl _ (he ⟨0, hc⟩))
  have hforward : pairMajority samples (u, v) = true := by
    simp only [pairMajority]
    simp [he]
    omega
  have hreverse : pairMajority samples (v, u) = false := by
    have hn : ∀ i, ¬(samples i).val v < (samples i).val u := fun i => not_lt.mpr (le_of_lt (he i))
    simp [pairMajority, hn, Nat.ne_of_gt hc]
  by_cases hlt : u < v <;> simp [predictsBefore, hne, hlt, hforward, hreverse]

end GeneralizedSorting
