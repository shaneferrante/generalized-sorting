import GeneralizedSorting.Reorient

/-! Public representation of undirected edges, with one arbitrary canonical
orientation. Relabelling changes directions but neither adjacency nor counts.
The graph's finite adjacency decision is an explicit input capability.
-/

namespace GeneralizedSorting

open Finset

def underlyingEdges {N : ℕ} (P : Finset (Fin N × Fin N)) (u v : Fin N) : Prop :=
  (u, v) ∈ P ∨ (v, u) ∈ P

theorem relabelled_underlying {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (p : PairPrediction N) (u v : Fin N) :
    underlyingEdges (relabelled entry p).arcs u v ↔ underlyingEdges entry.arcs u v := by
  constructor
  · intro he
    rcases he with he | he
    · obtain ⟨e, he, heq⟩ := mem_image.mp he
      rcases reorient_cases p e with hd | hr
      · exact Or.inl ((hd.symm.trans heq) ▸ he)
      · have hx : e = (v, u) := by simpa using congrArg Prod.swap (hr.symm.trans heq)
        exact Or.inr (hx ▸ he)
    · obtain ⟨e, he, heq⟩ := mem_image.mp he
      rcases reorient_cases p e with hd | hr
      · exact Or.inr ((hd.symm.trans heq) ▸ he)
      · have hx : e = (u, v) := by simpa using congrArg Prod.swap (hr.symm.trans heq)
        exact Or.inl (hx ▸ he)
  · intro he
    rcases he with he | he
    · rcases reorient_cases p (u, v) with hd | hr
      · exact Or.inl (mem_image.mpr ⟨(u, v), he, hd⟩)
      · exact Or.inr (mem_image.mpr ⟨(u, v), he, hr⟩)
    · rcases reorient_cases p (v, u) with hd | hr
      · exact Or.inr (mem_image.mpr ⟨(v, u), he, hd⟩)
      · exact Or.inl (mem_image.mpr ⟨(v, u), he, hr⟩)

def publicEdges {N : ℕ} (G : Input N) [DecidableRel G.Adj] : PredictedEdges G where
  arcs := univ.filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
  legal := fun he => (mem_filter.mp he).2.2
  asymmetric := by
    intro u v he hf
    exact lt_asymm (mem_filter.mp he).2.1 (mem_filter.mp hf).2.1

theorem publicEdges_underlying {N : ℕ} (G : Input N) [DecidableRel G.Adj] (u v : Fin N) :
    underlyingEdges (publicEdges G).arcs u v ↔ G.Adj u v := by
  constructor
  · rintro (he | he)
    · exact (publicEdges G).legal he
    · exact ((publicEdges G).legal he).symm
  · intro hadj
    rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hlt, hadj⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _, hgt, hadj.symm⟩)

theorem arcSet_card_le_square {N : ℕ} (P : Finset (Fin N × Fin N)) : P.card ≤ N ^ 2 := by
  simpa [pow_two] using P.card_le_univ

end GeneralizedSorting
