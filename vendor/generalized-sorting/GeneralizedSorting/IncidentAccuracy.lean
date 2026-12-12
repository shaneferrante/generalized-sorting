import GeneralizedSorting.Reorient
import GeneralizedSorting.LocalSupport

/-! Exact incident-row/error correspondence for the learner's returned labels.
The constructed orientation may be cyclic. Each original undirected edge is
represented once, so incident degree and error cardinalities incur no factor two.
-/

namespace GeneralizedSorting

open Finset

def incidentIndices {N : ℕ} {G : Input N} (entry : PredictedEdges G) (v : Fin N) :=
  arcIndices entry.arcs (incidentArcs entry.arcs v)

theorem incidentIndices_card {N : ℕ} {G : Input N} (entry : PredictedEdges G) (v : Fin N) :
    (incidentIndices entry v).card = arcDegree entry.arcs v := by
  rw [incidentIndices, arcIndices_card entry.arcs (incidentArcs entry.arcs v) (filter_subset _ _)]
  exact incidentArcs_card _ v (fun _ he => (entry.legal he).ne)

theorem reorient_error_iff {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (p : PairPrediction N) (h : HiddenOrder G) (e : Fin N × Fin N) (he : e ∈ entry.arcs) :
    ¬h.Before (reorient p e).1 (reorient p e).2 ↔ p e.1 e.2 ≠ decide (h.Before e.1 e.2) := by
  have hne := h.rank.injective.ne (entry.legal he).ne
  cases hp : p e.1 e.2 <;> simp [reorient, hp, HiddenOrder.Before]
  omega

theorem incident_errors_card {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (h : HiddenOrder G) (v : Fin N) :
    (incidentArcs (arcErrors h entry.arcs) v).card =
      (badIn h entry.arcs v).card + (badOut h entry.arcs v).card := by
  have hout : outNeighbors (arcErrors h entry.arcs) v = badOut h entry.arcs v := by
    ext b; simp [outNeighbors, arcErrors, badOut]
  have hin : inNeighbors (arcErrors h entry.arcs) v = badIn h entry.arcs v := by
    ext a; simp [inNeighbors, arcErrors, badIn]
  rw [incidentArcs_card (arcErrors h entry.arcs) v (fun _ he => (entry.legal (mem_filter.mp he).1).ne), arcDegree,
    ← outNeighbors_card, ← inNeighbors_card, hout, hin, Nat.add_comm]

theorem relabelled_row_errors {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (p : PairPrediction N) (h : HiddenOrder G) (v : Fin N) :
    (disagreements (incidentIndices entry v) (edgeLabels (entryQuery entry) p)
      (fun i => (entryQuery entry i).answer h)).card =
      (incidentArcs (arcErrors h (relabelled entry p).arcs) v).card := by
  apply card_bij (fun i _ => reorient p (arcAt entry.arcs i))
  · intro i hi
    obtain ⟨hi, hbad⟩ := mem_filter.mp hi
    have hi' := (mem_arcIndices _ _ _).mp hi
    have hirow := (mem_filter.mp hi').2
    have hb : ¬h.Before (reorient p (arcAt entry.arcs i)).1 (reorient p (arcAt entry.arcs i)).2 := by
      apply (reorient_error_iff entry p h _ (arcAt_mem _ _)).mpr
      simpa [edgeLabels, entryQuery, Query.answer, HiddenOrder.Before] using hbad
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨arcAt entry.arcs i, arcAt_mem _ _, rfl⟩, hb⟩,
      (reorient_incident p _ v).mpr hirow⟩
  · intro i _ j _ hij
    exact arcAt_injective entry.arcs ((reorient_injOn entry p) (arcAt_mem _ _) (arcAt_mem _ _) hij)
  · intro e he
    obtain ⟨he, hv⟩ := mem_filter.mp he
    obtain ⟨he, hb⟩ := mem_filter.mp he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    obtain ⟨i, hi⟩ := arcAt_surjective entry.arcs hf
    refine ⟨i, ?_, by rw [hi]⟩
    apply mem_filter.mpr
    constructor
    · apply (mem_arcIndices _ _ _).mpr
      rw [hi]
      exact mem_filter.mpr ⟨hf, (reorient_incident p f v).mp hv⟩
    · have hbad := (reorient_error_iff entry p h f hf).mp hb
      simpa [edgeLabels, entryQuery, Query.answer, HiddenOrder.Before, hi] using hbad

theorem relabelled_row_accurate {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (p : PairPrediction N) (h : HiddenOrder G) (r : ℕ)
    (hrows : ∀ v, r * (disagreements (incidentIndices entry v) (edgeLabels (entryQuery entry) p)
      (fun i => (entryQuery entry i).answer h)).card ≤ (incidentIndices entry v).card) :
    RowAccurate h (relabelled entry p).arcs r := by
  intro v
  have hv := hrows v
  rw [relabelled_row_errors, incident_errors_card, incidentIndices_card] at hv
  rw [relabelled_degree]
  exact hv

theorem localSuccess_row_accurate {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (h : HiddenOrder G) (r : ℕ) (s : LocalState N entry.arcs.card (localMistakeCap N))
    (hs : LocalSuccess (entryQuery entry) (incidentIndices entry) h r s) :
    ∃ p, s.status = .finished p ∧ RowAccurate h (relabelled entry p).arcs r := by
  obtain ⟨_, p, hp, hrows⟩ := hs
  exact ⟨p, hp, relabelled_row_accurate entry p h r hrows⟩

end GeneralizedSorting
