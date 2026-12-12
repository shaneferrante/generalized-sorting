import GeneralizedSorting.ReduceRounds

namespace GeneralizedSorting

open Finset

theorem reduceValid_cover_underlying {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (h : HiddenOrder G) (out : ReduceOutput G) (hv : ReduceValid entry h out)
    (u v : Fin N) (he : underlyingEdges entry.arcs u v) :
    underlyingEdges out.predicted.arcs u v ∨ underlyingEdges out.leftover.arcs u v ∨
      underlyingEdges out.known u v := by
  rcases he with he | he
  · exact hv.2.2.2 (u, v) he
  · rcases hv.2.2.2 (v, u) he with hp | hl | hq
    · exact Or.inl ((underlyingEdges_symm _ _ _).mp hp)
    · exact Or.inr (Or.inl ((underlyingEdges_symm _ _ _).mp hl))
    · exact Or.inr (Or.inr ((underlyingEdges_symm _ _ _).mp hq))

theorem reduceStop_valid {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G) (hQ : Compatible Q h.rank) :
    ReduceValid entry h (reduceStop entry Q) := reduceAbort_valid entry Q h hQ

theorem reduceJoin_valid {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (h : HiddenOrder G) (first last : ReduceOutput G) (hfirst : ReduceValid entry h first)
    (hlast : ReduceValid first.leftover h last) (hQ : first.known ⊆ last.known) :
    ReduceValid entry h (reduceJoin first last) := by
  refine ⟨hlast.1, ?_, ?_, ?_⟩
  · intro u v he
    rcases (mergePredicted_underlying _ _ _ _).mp he with hf | hl
    · exact hfirst.2.1 u v hf
    · exact hfirst.2.2.1 u v (hlast.2.1 u v hl)
  · intro u v he
    exact hfirst.2.2.1 u v (hlast.2.2.1 u v he)
  · intro e he
    rcases hfirst.2.2.2 e he with hp | hl | hq
    · exact Or.inl ((mergePredicted_underlying _ _ _ _).mpr (Or.inl hp))
    · rcases reduceValid_cover_underlying _ h last hlast _ _ hl with hp | hl | hq
      · exact Or.inl ((mergePredicted_underlying _ _ _ _).mpr (Or.inr hp))
      · exact Or.inr (Or.inl hl)
      · exact Or.inr (Or.inr hq)
    · exact Or.inr (Or.inr (underlyingEdges_mono hQ hq))

theorem reduceStop_good {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G) (hQ : Compatible Q h.rank)
    (M fuel : ℕ) (hm : entry.arcs.card ≤ M) : ReductionGood entry h M fuel (reduceStop entry Q) := by
  refine ⟨reduceStop_valid entry Q h hQ, rfl, hm, ?_⟩
  simp [reduceStop, restrictPredicted, arcErrors]

theorem reduceJoin_good {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (h : HiddenOrder G) (M fuel : ℕ) (first last : ReduceOutput G)
    (hfirst : ReduceGood entry h first) (hlast : ReductionGood first.leftover h M fuel last)
    (hQ : first.known ⊆ last.known) : ReductionGood entry h M (fuel + 1) (reduceJoin first last) := by
  refine ⟨reduceJoin_valid entry h first last hfirst.1 hlast.1 hQ, hlast.2.1, hlast.2.2.1, ?_⟩
  have he := mergePredicted_errors first.predicted last.predicted h
  have h1 := hfirst.2.2.1
  have h2 := hlast.2.2.2
  change (arcErrors h (mergePredicted first.predicted last.predicted).arcs).card ≤ _
  nlinarith

theorem reduceRounds_support {N : ℕ} {G : Input N} (M accuracy fuel : ℕ)
    (entry : PredictedEdges G) (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G)
    (hQ : Compatible Q h.rank) (out : ReduceOutput G)
    (ho : out ∈ ((reduceRounds M accuracy fuel entry Q).law (fun q => q.answer h)).support) :
    Q ⊆ out.known ∧ ReduceValid entry h out := by
  induction fuel generalizing entry Q out with
  | zero =>
    unfold reduceRounds at ho
    split_ifs at ho
    · rw [QueryProgram.law, PMF.mem_support_pure_iff] at ho
      subst out; exact ⟨Subset.rfl, reduceStop_valid entry Q h hQ⟩
    · rw [QueryProgram.law, PMF.mem_support_pure_iff] at ho
      subst out; exact ⟨Subset.rfl, reduceAbort_valid entry Q h hQ⟩
  | succ fuel ih =>
    unfold reduceRounds at ho
    split_ifs at ho with hstop
    · rw [QueryProgram.law, PMF.mem_support_pure_iff] at ho
      subst out; exact ⟨Subset.rfl, reduceStop_valid entry Q h hQ⟩
    · rw [QueryProgram.law_bind] at ho
      obtain ⟨mid, hm, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
      have hmid := reduceProgram_support entry accuracy Q h hQ mid hm
      split_ifs at ho with hcontinue
      · rw [QueryProgram.law_map] at ho
        obtain ⟨last, hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
        have hlast := ih mid.leftover mid.known hmid.2.1 last hl
        exact ⟨hmid.1.trans hlast.1, reduceJoin_valid entry h mid last hmid.2 hlast.2 hlast.1⟩
      · rw [QueryProgram.law, PMF.mem_support_pure_iff] at ho
        subst out; exact hmid

end GeneralizedSorting
