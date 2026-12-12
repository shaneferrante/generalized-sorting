import GeneralizedSorting.CycleBridge

/-! Restrict the finite matrix to the actual degree-bucket vertex sets. -/

namespace GeneralizedSorting

variable {n : ℕ}

def bucketMatrix (L R : Finset (Fin n)) (P : Finset (Fin n × Fin n))
    (u : L) (v : R) : Bool := decide (((u : Fin n), (v : Fin n)) ∈ P)

theorem bucket_edgeCount (L R : Finset (Fin n)) (P : Finset (Fin n × Fin n))
    (hsupport : ∀ e ∈ P, e.1 ∈ L ∧ e.2 ∈ R) :
    Bipartite.edgeCount (bucketMatrix L R P) = (P.card : ℝ) := by
  have hcard : (Finset.univ.filter (fun ab : L × R =>
      bucketMatrix L R P ab.1 ab.2 = true)).card = P.card := by
    apply Finset.card_bij (fun ab _ => ((ab.1 : Fin n), (ab.2 : Fin n)))
    · intro ab hab
      simpa [bucketMatrix] using hab
    · intro ab hab cd hcd heq
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.fst heq
      · apply Subtype.ext
        exact congrArg Prod.snd heq
    · intro e he
      obtain ⟨hl, hr⟩ := hsupport e he
      refine ⟨(⟨e.1, hl⟩, ⟨e.2, hr⟩), ?_, rfl⟩
      simp [bucketMatrix, he]
  rw [Bipartite.edgeCount_eq_card, hcard]

def liftBucketCycle {L R : Finset (Fin n)} (z : (L × L) × (R × R)) :
    (Fin n × Fin n) × (Fin n × Fin n) :=
  (((z.1.1 : Fin n), (z.1.2 : Fin n)), ((z.2.1 : Fin n), (z.2.2 : Fin n)))

theorem liftBucketCycle_injective (L R : Finset (Fin n)) :
    Function.Injective (@liftBucketCycle n L R) := by
  intro z w h
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun q => q.1.1) h
    · apply Subtype.ext
      exact congrArg (fun q => q.1.2) h
  · apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun q => q.2.1) h
    · apply Subtype.ext
      exact congrArg (fun q => q.2.2) h

theorem bucket_cycleRepresentations_le (L R : Finset (Fin n)) (P : Finset (Fin n × Fin n)) :
    (Bipartite.cycleRepresentations (bucketMatrix L R P)).card ≤
      (Bipartite.cycleRepresentations (edgeMatrix P)).card := by
  apply Finset.card_le_card_of_injOn liftBucketCycle
  · intro z hz
    change z ∈ Bipartite.cycleRepresentations (bucketMatrix L R P) at hz
    simp only [Bipartite.cycleRepresentations, bucketMatrix, Finset.mem_filter,
      Finset.mem_product, Finset.mem_offDiag, Finset.mem_univ, true_and,
      decide_eq_true_eq] at hz
    apply (cycleRepresentations_mem P _).mpr
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      exact hz.1.1 (Subtype.ext heq)
    · intro heq
      exact hz.1.2 (Subtype.ext heq)
    · simpa [rectangleEdges, liftBucketCycle, Finset.insert_subset_iff,
        and_assoc, and_left_comm, and_comm] using hz.2
  · exact (liftBucketCycle_injective L R).injOn

theorem bucket_fourCycleCount_le (L R : Finset (Fin n)) (P : Finset (Fin n × Fin n)) :
    Bipartite.fourCycleCount (bucketMatrix L R P) ≤
      Bipartite.fourCycleCount (edgeMatrix P) := by
  have h : ((Bipartite.cycleRepresentations (bucketMatrix L R P)).card : ℝ) ≤
      (Bipartite.cycleRepresentations (edgeMatrix P)).card := by
    exact_mod_cast bucket_cycleRepresentations_le L R P
  rw [← Bipartite.fourCycleCount_eq_card, ← Bipartite.fourCycleCount_eq_card] at h
  linarith

end GeneralizedSorting
