import GeneralizedSorting.LearningGuarantee

/-! Produce one direction for every original input edge, prioritizing certified
answers over retained predictions. Assembly cannot add an error once coverage
has been proved; cyclic predictions remain permitted.
-/

namespace GeneralizedSorting

open Finset

def assemblePairPrediction {N : ℕ} (Q P : Finset (Fin N × Fin N)) : PairPrediction N := fun u v =>
  if (u, v) ∈ Q then true else if (v, u) ∈ Q then false else decide ((u, v) ∈ P)

def assemblePrediction {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (Q : Finset (Fin N × Fin N)) (P : PredictedEdges G) : PredictedEdges G :=
  relabelled entry (assemblePairPrediction Q P.arcs)

theorem assembled_error_mem {N : ℕ} {G : Input N} (Q P : Finset (Fin N × Fin N))
    (h : HiddenOrder G) (hQ : Compatible Q h.rank) (e : Fin N × Fin N)
    (hcover : underlyingEdges P e.1 e.2 ∨ underlyingEdges Q e.1 e.2)
    (herr : ¬h.Before (reorient (assemblePairPrediction Q P) e).1
      (reorient (assemblePairPrediction Q P) e).2) :
    reorient (assemblePairPrediction Q P) e ∈ P := by
  by_cases hq : (e.1, e.2) ∈ Q
  · have heq : reorient (assemblePairPrediction Q P) e = e := by simp [assemblePairPrediction, reorient, hq]
    rw [heq] at herr
    exact (herr (hQ e hq)).elim
  · by_cases hq' : (e.2, e.1) ∈ Q
    · have heq : reorient (assemblePairPrediction Q P) e = e.swap := by simp [assemblePairPrediction, reorient, hq, hq']
      rw [heq] at herr
      exact (herr (hQ e.swap hq')).elim
    · have hp : underlyingEdges P e.1 e.2 := hcover.resolve_right (by simp [underlyingEdges, hq, hq'])
      by_cases he : (e.1, e.2) ∈ P
      · simp [assemblePairPrediction, reorient, hq, hq', he]
      · have he' := hp.resolve_left he
        simpa [assemblePairPrediction, reorient, hq, hq', he] using he'

theorem assemblePrediction_errors_subset {N : ℕ} {G : Input N} (entry P : PredictedEdges G)
    (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G) (hQ : Compatible Q h.rank)
    (hcover : ∀ e ∈ entry.arcs, underlyingEdges P.arcs e.1 e.2 ∨ underlyingEdges Q e.1 e.2) :
    arcErrors h (assemblePrediction entry Q P).arcs ⊆ arcErrors h P.arcs := by
  intro e he
  obtain ⟨he, herr⟩ := mem_filter.mp he
  obtain ⟨f, hf, rfl⟩ := mem_image.mp he
  exact mem_filter.mpr ⟨assembled_error_mem Q P.arcs h hQ f (hcover f hf) herr, herr⟩

theorem assemblePrediction_good {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (h : HiddenOrder G) (M fuel : ℕ) (out : ReduceOutput G) (hg : LearningGood entry h M fuel out) :
    ((arcErrors h (assemblePrediction entry out.known out.predicted).arcs).card : ℝ) ≤
      N * fuel + Real.sqrt ((terminalScale N : ℝ) * M) := by
  have hcover : ∀ e ∈ entry.arcs,
      underlyingEdges out.predicted.arcs e.1 e.2 ∨ underlyingEdges out.known e.1 e.2 := by
    intro e he
    rcases hg.1.2.2.2 e he with hp | hl | hq
    · exact Or.inl hp
    · simp [hg.2.2.1, underlyingEdges] at hl
    · exact Or.inr hq
  have hb : ((arcErrors h (assemblePrediction entry out.known out.predicted).arcs).card : ℝ) ≤
      (arcErrors h out.predicted.arcs).card := by
    exact_mod_cast card_le_card (assemblePrediction_errors_subset entry out.predicted out.known h hg.1.1 hcover)
  exact hb.trans hg.2.2.2

def fullPredictionProgram {N : ℕ} {G : Input N} (M accuracy fuel : ℕ)
    (entry : PredictedEdges G) (Q : Finset (Fin N × Fin N)) : QueryProgram G (PredictedEdges G) :=
  (learningProgram M accuracy fuel entry Q).map (fun out => assemblePrediction entry out.known out.predicted)

noncomputable def fullPredictionFailure {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (M fuel : ℕ) : Finset (PredictedEdges G) := by
  classical
  exact univ.filter (fun P => N * fuel + Real.sqrt ((terminalScale N : ℝ) * M) <
    ((arcErrors h P.arcs).card : ℝ))

theorem fullPredictionProgram_failure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (M accuracy fuel : ℕ) (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G)
    (hQ : Compatible Q h.rank) (hn : 0 < N) (ha : 0 < accuracy)
    (hdense : 16 * (N : ℝ) * Real.sqrt (((degreeIndices N).card : ℝ) * N) ≤ M)
    (hcap : entry.arcs.card ≤ 2 ^ fuel * M) :
    eventProbability ((fullPredictionProgram M accuracy fuel entry Q).law (fun q => q.answer h))
      (fullPredictionFailure h M fuel) ≤ (fuel * (1 + ((degreeIndices N).card : ℝ) ^ 2) + 1) / accuracy := by
  classical
  rw [fullPredictionProgram, QueryProgram.law_map]
  apply (eventProbability_map_bad_le _ _ _ (learningFailure entry h M fuel) ?_).trans
    (learningProgram_failure entry M accuracy fuel Q h hQ hn ha hdense hcap)
  intro out _ hout
  have hg : LearningGood entry h M fuel out := by simpa [learningFailure] using hout
  simpa [fullPredictionFailure, not_lt] using assemblePrediction_good entry h M fuel out hg

theorem fullPredictionProgram_covers {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (M accuracy fuel : ℕ) (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G)
    (out : PredictedEdges G)
    (ho : out ∈ ((fullPredictionProgram M accuracy fuel entry Q).law (fun q => q.answer h)).support)
    (u v : Fin N) : underlyingEdges out.arcs u v ↔ underlyingEdges entry.arcs u v := by
  rw [fullPredictionProgram, QueryProgram.law_map] at ho
  obtain ⟨s, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  exact relabelled_underlying entry _ u v

theorem fullPredictionProgram_queries {N : ℕ} {G : Input N} (M C fuel : ℕ)
    (entry : PredictedEdges G) (Q : Finset (Fin N × Fin N)) (hn : 0 < N) (hM : 0 < M) :
    ((fullPredictionProgram M ((N + 1) ^ C) fuel entry Q).queryCount : ℝ) ≤
      2 * (reductionQueryScale N C : ℝ) / M +
        60 * (C + 6) * (Real.sqrt ((terminalScale N : ℝ) * M) + terminalScale N) := by
  have hmap : ((fullPredictionProgram M ((N + 1) ^ C) fuel entry Q).queryCount : ℝ) ≤
      ((learningProgram M ((N + 1) ^ C) fuel entry Q).queryCount : ℝ) := by
    exact_mod_cast QueryProgram.map_queries_le _ _
  exact hmap.trans (learningProgram_queries M C fuel entry Q hn hM)

end GeneralizedSorting
