import GeneralizedSorting.ReduceCost

/-! Merge partial predictions with priority to the first. This avoids any
consistency/transitivity requirement and never duplicates an undirected edge.
-/

namespace GeneralizedSorting

open Finset

instance {N : ℕ} (P : Finset (Fin N × Fin N)) (u v : Fin N) : Decidable (underlyingEdges P u v) :=
  inferInstanceAs (Decidable ((u, v) ∈ P ∨ (v, u) ∈ P))

def mergePredicted {N : ℕ} {G : Input N} (P Q : PredictedEdges G) : PredictedEdges G where
  arcs := P.arcs ∪ Q.arcs.filter (fun e => ¬underlyingEdges P.arcs e.1 e.2)
  legal := by
    intro u v he
    rcases mem_union.mp he with hp | hq
    · exact P.legal hp
    · exact Q.legal (mem_filter.mp hq).1
  asymmetric := by
    intro u v he hf
    rcases mem_union.mp he with hp | hq <;> rcases mem_union.mp hf with hp' | hq'
    · exact P.asymmetric hp hp'
    · exact (mem_filter.mp hq').2 (Or.inr hp)
    · exact (mem_filter.mp hq).2 (Or.inr hp')
    · exact Q.asymmetric (mem_filter.mp hq).1 (mem_filter.mp hq').1

theorem mergePredicted_underlying {N : ℕ} {G : Input N} (P Q : PredictedEdges G) (u v : Fin N) :
    underlyingEdges (mergePredicted P Q).arcs u v ↔
      underlyingEdges P.arcs u v ∨ underlyingEdges Q.arcs u v := by
  by_cases hp : underlyingEdges P.arcs u v
  · constructor
    · intro _; exact Or.inl hp
    · intro _
      exact hp.imp (fun he => mem_union_left _ he) (fun he => mem_union_left _ he)
  · have hp' : ¬underlyingEdges P.arcs v u := fun hx => hp ((underlyingEdges_symm _ _ _).mp hx)
    simp [mergePredicted, underlyingEdges] at hp hp' ⊢
    tauto

theorem mergePredicted_errors {N : ℕ} {G : Input N} (P Q : PredictedEdges G) (h : HiddenOrder G) :
    (arcErrors h (mergePredicted P Q).arcs).card ≤ (arcErrors h P.arcs).card + (arcErrors h Q.arcs).card := by
  apply (card_le_card ?_).trans (card_union_le _ _)
  intro e he
  obtain ⟨he, hb⟩ := mem_filter.mp he
  rcases mem_union.mp he with hp | hq
  · exact mem_union_left _ (mem_filter.mpr ⟨hp, hb⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hq).1, hb⟩)

end GeneralizedSorting
