import GeneralizedSorting.QueryAll
import GeneralizedSorting.DegreeBuckets

/-! Executable full side queries and public four-cycle certification.
The algorithm consults public knowledge only. Hidden ranks appear solely in
correctness and gain theorems. Entry degrees stay fixed as the core shrinks.
-/

namespace GeneralizedSorting

open Finset

def sideArcs {N : ℕ} (P : Finset (Fin N × Fin N)) (u v : Fin N) :=
  P.filter (fun e => e.1 = u ∨ e.2 = v)

theorem sideArcs_card_le {N : ℕ} (P : Finset (Fin N × Fin N)) (u v : Fin N) :
    (sideArcs P u v).card ≤ arcDegree P u + arcDegree P v := by
  have hs : sideArcs P u v = P.filter (fun e => e.1 = u) ∪ P.filter (fun e => e.2 = v) := by
    ext e; simp [sideArcs, and_or_left]
  rw [hs]
  have hc := card_union_le (P.filter (fun e => e.1 = u)) (P.filter (fun e => e.2 = v))
  unfold arcDegree
  omega

def publicWitnesses {N : ℕ} (P Q : Finset (Fin N × Fin N)) (u v : Fin N) :=
  (witnesses P u v).filter (fun ab => (ab.1, v) ∈ Q ∧ (u, ab.2) ∈ Q)

def publicCertified {N : ℕ} (P Q : Finset (Fin N × Fin N)) (u v : Fin N) :=
  if (v, u) ∈ Q then publicWitnesses P Q u v else ∅

theorem publicCertified_subset {N : ℕ} (P Q : Finset (Fin N × Fin N)) (u v : Fin N) :
    publicCertified P Q u v ⊆ P := by
  unfold publicCertified
  split_ifs
  · exact (filter_subset _ _).trans (filter_subset _ _)
  · exact empty_subset _

theorem publicCertified_sound {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (P Q : Finset (Fin N × Fin N)) (u v : Fin N) (hQ : Compatible Q h.rank) :
    Compatible (publicCertified P Q u v) h.rank := by
  intro e he
  unfold publicCertified at he
  split_ifs at he with hc
  · obtain ⟨_, hl, hr⟩ := mem_filter.mp he
    exact witness_inference h (hQ _ hc) (hQ _ hl) (hQ _ hr)
  · simp at he

def sideQueries {N : ℕ} {G : Input N} (entry : PredictedEdges G) (u v : Fin N) :=
  arcQueries (sideArcs entry.arcs u v) (fun _ he => entry.legal (mem_filter.mp he).1)

def expansionOutcome {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (u v : Fin N) (oracle : Query G → Bool) :=
  let Q' := queryAllOutcome oracle (sideQueries entry u v) Q
  let C := publicCertified P Q' u v
  (Q' ∪ C, C)

def expansionProgram {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (u v : Fin N) :
    QueryProgram G (Finset (Fin N × Fin N) × Finset (Fin N × Fin N)) :=
  (queryAll (sideQueries entry u v) Q).map (fun Q' =>
    let C := publicCertified P Q' u v
    (Q' ∪ C, C))

theorem expansionProgram_law {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (u v : Fin N) (oracle : Query G → Bool) :
    (expansionProgram entry P Q u v).law oracle = PMF.pure (expansionOutcome entry P Q u v oracle) := by
  rw [expansionProgram, QueryProgram.law_map, queryAll_law, PMF.pure_map]
  rfl

theorem expansionProgram_queries {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (u v : Fin N) :
    (expansionProgram entry P Q u v).queryCount ≤ arcDegree entry.arcs u + arcDegree entry.arcs v := by
  apply (QueryProgram.map_queries_le _ _).trans
  rw [queryAll_queries, sideQueries, arcQueries_length]
  exact sideArcs_card_le _ _ _

theorem expansionProgram_bits {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (u v : Fin N) :
    (expansionProgram entry P Q u v).bitCount = 0 := by
  have hb := QueryProgram.map_bits_le (queryAll (sideQueries entry u v) Q)
    (fun Q' => (Q' ∪ publicCertified P Q' u v, publicCertified P Q' u v))
  rw [queryAll_bits] at hb
  exact Nat.eq_zero_of_le_zero hb

theorem expansionOutcome_known {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (u v : Fin N) (h : HiddenOrder G)
    (hQ : Compatible Q h.rank) :
    Q ⊆ (expansionOutcome entry P Q u v (fun q => q.answer h)).1 ∧
    Compatible (expansionOutcome entry P Q u v (fun q => q.answer h)).1 h.rank := by
  refine ⟨(queryAllOutcome_extends _ _ _).trans subset_union_left, ?_⟩
  have hknown := queryAllOutcome_sound h (sideQueries entry u v) Q hQ
  intro e he
  rcases mem_union.mp he with he | he
  · exact hknown _ he
  · exact publicCertified_sound h P _ u v hknown e he

theorem expansionOutcome_certified {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (u v : Fin N) (h : HiddenOrder G)
    (hQ : Compatible Q h.rank) (hsub : P ⊆ entry.arcs) (hcenter : (u, v) ∈ P)
    (hinv : h.Before v u) :
    (expansionOutcome entry P Q u v (fun q => q.answer h)).2 = certifiedWitnesses h P u v := by
  let Q' := queryAllOutcome (fun q => q.answer h) (sideQueries entry u v) Q
  have hmem : (u, v) ∈ sideArcs entry.arcs u v := mem_filter.mpr ⟨hsub hcenter, Or.inl rfl⟩
  obtain ⟨q, hq, ht, hh⟩ := arcQueries_contains (sideArcs entry.arcs u v)
    (fun _ he => entry.legal (mem_filter.mp he).1) (u, v) hmem
  have ha : q.answer h = false := by
    have hn : ¬ h.Before u v := h.before_asymm hinv
    simpa [Query.answer, ht, hh, HiddenOrder.Before] using hn
  have hc : (v, u) ∈ Q' := by
    have hk := queryAllOutcome_contains (fun q => q.answer h) (sideQueries entry u v) Q q hq
    simpa [answerArc, ha, ht, hh] using hk
  change publicCertified P Q' u v = _
  rw [publicCertified, if_pos hc]
  ext e
  simp only [publicWitnesses, certifiedWitnesses, mem_filter]
  constructor
  · rintro ⟨hw, hl, hr⟩
    have hs := queryAllOutcome_sound h (sideQueries entry u v) Q hQ
    exact ⟨hw, hs _ hl, hs _ hr⟩
  · rintro ⟨hw, hl, hr⟩
    have hw' := mem_witnesses.mp hw
    refine ⟨hw, ?_, ?_⟩
    · exact (queryAllOutcome_arc_answers h (sideArcs entry.arcs u v) _ Q hQ (e.1, v)
        (mem_filter.mpr ⟨hsub hw'.2.2.2.2, Or.inr rfl⟩)).mpr hl
    · exact (queryAllOutcome_arc_answers h (sideArcs entry.arcs u v) _ Q hQ (u, e.2)
        (mem_filter.mpr ⟨hsub hw'.2.2.2.1, Or.inl rfl⟩)).mpr hr

theorem expansionOutcome_gain {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (u v : Fin N) (h : HiddenOrder G) (T : ℕ)
    (hQ : Compatible Q h.rank) (hsub : P ⊆ entry.arcs) (hcenter : (u, v) ∈ P)
    (hinv : h.Before v u) (many : T ≤ (witnesses P u v).card)
    (few : 2 * ((badIn h P v).card * (outNeighbors P u).card +
      (inNeighbors P v).card * (badOut h P u).card) ≤ T) :
    T ≤ 2 * (expansionOutcome entry P Q u v (fun q => q.answer h)).2.card := by
  rw [expansionOutcome_certified entry P Q u v h hQ hsub hcenter hinv]
  exact certifiedWitnesses_half h P u v T many few

end GeneralizedSorting
