import GeneralizedSorting.TerminalProgram

/-! Compose the capped dense reduction with terminal learning. A public size
check caps terminal cost even on failed accuracy runs. Repair is not included.
-/

namespace GeneralizedSorting

open Finset

def learningAfterRounds {N : ℕ} {G : Input N} (M accuracy : ℕ)
    (s : ReduceOutput G) : QueryProgram G (ReduceOutput G) :=
  if s.finished = true ∧ s.leftover.arcs.card ≤ M then
    (terminalProgram s.leftover accuracy s.known).map (reduceJoin s)
  else .ret { s with finished := false }

def learningProgram {N : ℕ} {G : Input N} (M accuracy fuel : ℕ)
    (entry : PredictedEdges G) (Q : Finset (Fin N × Fin N)) : QueryProgram G (ReduceOutput G) :=
  (reduceRounds M accuracy fuel entry Q).bind (learningAfterRounds M accuracy)

def LearningGood {N : ℕ} {G : Input N} (entry : PredictedEdges G) (h : HiddenOrder G)
    (M fuel : ℕ) (out : ReduceOutput G) : Prop :=
  ReduceValid entry h out ∧ out.finished = true ∧ out.leftover.arcs = ∅ ∧
    ((arcErrors h out.predicted.arcs).card : ℝ) ≤ N * fuel + Real.sqrt ((terminalScale N : ℝ) * M)

noncomputable def learningFailure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (h : HiddenOrder G) (M fuel : ℕ) : Finset (ReduceOutput G) := by
  classical
  exact univ.filter (fun s => ¬LearningGood entry h M fuel s)

theorem terminal_join_good {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (h : HiddenOrder G) (M fuel : ℕ) (first last : ReduceOutput G)
    (hfirst : ReductionGood entry h M fuel first) (hlast : TerminalGood first.leftover h last)
    (hQ : first.known ⊆ last.known) : LearningGood entry h M fuel (reduceJoin first last) := by
  refine ⟨reduceJoin_valid entry h first last hfirst.1 hlast.1 hQ, hlast.2.1, hlast.2.2.1, ?_⟩
  have he : ((arcErrors h (mergePredicted first.predicted last.predicted).arcs).card : ℝ) ≤
      (arcErrors h first.predicted.arcs).card + (arcErrors h last.predicted.arcs).card := by
    exact_mod_cast mergePredicted_errors first.predicted last.predicted h
  have h1 : ((arcErrors h first.predicted.arcs).card : ℝ) ≤ N * fuel := by exact_mod_cast hfirst.2.2.2
  have h2 := hlast.2.2.2
  have hM : (first.leftover.arcs.card : ℝ) ≤ M := by exact_mod_cast hfirst.2.2.1
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hM
    (show (0 : ℝ) ≤ terminalScale N by positivity))
  change ((arcErrors h (mergePredicted first.predicted last.predicted).arcs).card : ℝ) ≤ _
  linarith

theorem learningAfterRounds_support {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (M accuracy : ℕ) (s : ReduceOutput G) (h : HiddenOrder G) (hs : ReduceValid entry h s)
    (out : ReduceOutput G)
    (ho : out ∈ ((learningAfterRounds M accuracy s).law (fun q => q.answer h)).support) :
    s.known ⊆ out.known ∧ ReduceValid entry h out := by
  unfold learningAfterRounds at ho
  split_ifs at ho
  · rw [QueryProgram.law_map] at ho
    obtain ⟨last, hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
    have ht := terminalProgram_support s.leftover accuracy s.known h hs.1 last hl
    exact ⟨ht.1, reduceJoin_valid entry h s last hs ht.2 ht.1⟩
  · rw [QueryProgram.law, PMF.mem_support_pure_iff] at ho
    subst out; exact ⟨Subset.rfl, hs⟩

theorem learningProgram_support {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (M accuracy fuel : ℕ) (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G) (hQ : Compatible Q h.rank)
    (out : ReduceOutput G)
    (ho : out ∈ ((learningProgram M accuracy fuel entry Q).law (fun q => q.answer h)).support) :
    Q ⊆ out.known ∧ ReduceValid entry h out := by
  rw [learningProgram, QueryProgram.law_bind] at ho
  obtain ⟨s, hs, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
  have hround := reduceRounds_support M accuracy fuel entry Q h hQ s hs
  have hout := learningAfterRounds_support entry M accuracy s h hround.2 out ho
  exact ⟨hround.1.trans hout.1, hout.2⟩

end GeneralizedSorting
