import GeneralizedSorting.LocalLearner

/-! Support-level correctness of the actual subset test. Reindexing its
random samples changes only labels, not the public answers or stopping rule.
-/

namespace GeneralizedSorting

theorem scanOutcome_reindex {N m k : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (oracle : Query G → Bool) (index : Fin k → Fin m)
    (samples : List (Fin k)) (Q : Finset (Fin N × Fin N)) :
    let output := scanOutcome (fun i => edgeAt (index i)) (fun i => prediction (index i)) oracle samples Q
    (output.1, output.2.map index) = scanOutcome edgeAt prediction oracle (samples.map index) Q := by
  induction samples generalizing Q with
  | nil => rfl
  | cons i rest ih =>
    simp only [scanOutcome, List.map_cons]
    split_ifs
    · exact ih _
    · rfl

theorem subsetTest_support_scan {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (oracle : Query G → Bool) (Q : Finset (Fin N × Fin N))
    (S : Finset (Fin m)) (R confidence : ℕ) (output : TestOutput N m)
    (ho : output ∈ ((subsetTestProgram edgeAt prediction Q S R confidence).law oracle).support) :
    ∃ samples : List (Fin m), (∀ i ∈ samples, i ∈ S) ∧
      output = scanOutcome edgeAt prediction oracle samples Q := by
  unfold subsetTestProgram at ho
  split_ifs at ho with hS
  · rw [QueryProgram.law_map] at ho
    obtain ⟨small, hsmall, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
    rw [frozenTestProgram, QueryProgram.law_bind, QueryProgram.fromBits_law] at hsmall
    obtain ⟨samples, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsmall
    rw [scanTest_law, PMF.mem_support_pure_iff] at hs
    subst small
    refine ⟨(List.ofFn samples).map (subsetIndex S), ?_, ?_⟩
    · intro i hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact subsetIndex_mem S j
    · exact scanOutcome_reindex edgeAt prediction oracle (subsetIndex S) _ Q
  · rw [QueryProgram.law, PMF.mem_support_pure_iff] at ho
    exact ⟨[], by simp, ho⟩

theorem subsetTest_support_sound {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (h : HiddenOrder G) (Q : Finset (Fin N × Fin N))
    (hQ : Compatible Q h.rank) (S : Finset (Fin m)) (R confidence : ℕ) (output : TestOutput N m)
    (ho : output ∈ ((subsetTestProgram edgeAt prediction Q S R confidence).law (fun q => q.answer h)).support) :
    Q ⊆ output.1 ∧ Compatible output.1 h.rank := by
  obtain ⟨samples, _, rfl⟩ := subsetTest_support_scan edgeAt prediction _ Q S R confidence output ho
  exact ⟨scanOutcome_extends _ _ _ _ _, scanOutcome_sound _ _ h _ _ hQ⟩

theorem subsetTest_support_contraction {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : PairPrediction N) (h : HiddenOrder G) (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (hbal : BalancedPrediction Q prediction)
    (S : Finset (Fin m)) (R confidence : ℕ) (output : TestOutput N m)
    (ho : output ∈ ((subsetTestProgram edgeAt (fun i => prediction (edgeAt i).tail (edgeAt i).head)
      Q S R confidence).law (fun q => q.answer h)).support) (hi : output.2 ≠ none) :
    4 * extensionCount output.1 ≤ 3 * extensionCount Q := by
  obtain ⟨samples, _, rfl⟩ := subsetTest_support_scan edgeAt _ _ Q S R confidence output ho
  cases hc : (scanOutcome edgeAt (fun i => prediction (edgeAt i).tail (edgeAt i).head)
    (fun q => q.answer h) samples Q).2 with
  | none => exact (hi hc).elim
  | some i => exact scanOutcome_balanced_contraction edgeAt prediction h samples Q hbal i hc

theorem finiteExpect_mono_support {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a ≤ g a) : finiteExpect p f ≤ finiteExpect p g := by
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg
  · simp [(p.apply_eq_zero_iff a).mpr ha]

theorem eventProbability_mono_support {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) {A B : Finset α} (h : ∀ a ∈ p.support, a ∈ A → a ∈ B) :
    eventProbability p A ≤ eventProbability p B := by
  apply finiteExpect_mono_support
  intro a ha
  by_cases hA : a ∈ A
  · simp [hA, h a ha hA]
  · simp only [if_neg hA]
    split_ifs <;> norm_num

end GeneralizedSorting
