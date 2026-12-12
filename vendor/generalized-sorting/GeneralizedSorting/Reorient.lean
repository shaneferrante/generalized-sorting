import GeneralizedSorting.ArcIndex
import GeneralizedSorting.RowAccuracy

/-! Relabel each undirected input edge according to the learner's arbitrary
pair prediction. Input asymmetry ensures exactly one orientation per edge;
no consistency or transitivity of the prediction is required.
-/

namespace GeneralizedSorting

open Finset

def reorient {N : ℕ} (p : PairPrediction N) (e : Fin N × Fin N) : Fin N × Fin N :=
  if p e.1 e.2 then e else e.swap

theorem reorient_cases {N : ℕ} (p : PairPrediction N) (e : Fin N × Fin N) :
    reorient p e = e ∨ reorient p e = e.swap := by unfold reorient; split_ifs <;> simp

theorem reorient_injOn {N : ℕ} {G : Input N} (entry : PredictedEdges G) (p : PairPrediction N) :
    Set.InjOn (reorient p) entry.arcs := by
  intro e he f hf hEq
  rcases reorient_cases p e with hE | hE <;> rcases reorient_cases p f with hF | hF
  · exact hE.symm.trans (hEq.trans hF)
  · have hx : e = f.swap := hE.symm.trans (hEq.trans hF)
    exact (entry.asymmetric hf (show f.swap ∈ entry.arcs from hx ▸ he)).elim
  · have hx : e.swap = f := hE.symm.trans (hEq.trans hF)
    exact (entry.asymmetric he (show e.swap ∈ entry.arcs from hx.symm ▸ hf)).elim
  · have hx : e.swap = f.swap := hE.symm.trans (hEq.trans hF)
    exact Prod.swap_injective hx

theorem reorient_legal {N : ℕ} {G : Input N} (entry : PredictedEdges G) (p : PairPrediction N)
    {e : Fin N × Fin N} (he : e ∈ entry.arcs) : G.Adj (reorient p e).1 (reorient p e).2 := by
  rcases reorient_cases p e with hd | hr
  · simpa [hd] using entry.legal he
  · simpa [hr] using (entry.legal he).symm

def relabelled {N : ℕ} {G : Input N} (entry : PredictedEdges G) (p : PairPrediction N) : PredictedEdges G where
  arcs := entry.arcs.image (reorient p)
  legal := by
    intro u v he
    obtain ⟨e, he, heq⟩ := mem_image.mp he
    have h := reorient_legal entry p he
    rw [heq] at h
    exact h
  asymmetric := by
    intro u v he hf
    obtain ⟨e, he, heq⟩ := mem_image.mp he
    obtain ⟨f, hf, hfq⟩ := mem_image.mp hf
    have huv : u ≠ v := by
      have h := (reorient_legal entry p he).ne
      rw [heq] at h
      exact h
    rcases reorient_cases p e with hdir | hrev <;>
      rcases reorient_cases p f with hdir' | hrev'
    · have he' : e = (u, v) := hdir.symm.trans heq
      have hf' : f = (v, u) := hdir'.symm.trans hfq
      exact entry.asymmetric (he' ▸ he) (hf' ▸ hf)
    · have he' : e = (u, v) := hdir.symm.trans heq
      have hf' : f = (u, v) := by simpa using congrArg Prod.swap (hrev'.symm.trans hfq)
      have hef : e = f := he'.trans hf'.symm
      have hsame : (u, v) = (v, u) := heq.symm.trans ((congrArg (reorient p) hef).trans hfq)
      exact huv (congrArg Prod.fst hsame)
    · have he' : e = (v, u) := by simpa using congrArg Prod.swap (hrev.symm.trans heq)
      have hf' : f = (v, u) := hdir'.symm.trans hfq
      have hef : e = f := he'.trans hf'.symm
      have hsame : (u, v) = (v, u) := heq.symm.trans ((congrArg (reorient p) hef).trans hfq)
      exact huv (congrArg Prod.fst hsame)
    · have he' : e = (v, u) := by simpa using congrArg Prod.swap (hrev.symm.trans heq)
      have hf' : f = (u, v) := by simpa using congrArg Prod.swap (hrev'.symm.trans hfq)
      exact entry.asymmetric (he' ▸ he) (hf' ▸ hf)

theorem relabelled_card {N : ℕ} {G : Input N} (entry : PredictedEdges G) (p : PairPrediction N) :
    (relabelled entry p).arcs.card = entry.arcs.card := card_image_of_injOn (reorient_injOn entry p)

def incidentArcs {N : ℕ} (P : Finset (Fin N × Fin N)) (v : Fin N) :=
  P.filter (fun e => e.1 = v ∨ e.2 = v)

theorem incidentArcs_card {N : ℕ} (P : Finset (Fin N × Fin N)) (v : Fin N)
    (hloop : ∀ e ∈ P, e.1 ≠ e.2) : (incidentArcs P v).card = arcDegree P v := by
  have heq : incidentArcs P v = P.filter (fun e => e.1 = v) ∪ P.filter (fun e => e.2 = v) := by
    ext e; simp [incidentArcs, and_or_left]
  have hd : Disjoint (P.filter (fun e => e.1 = v)) (P.filter (fun e => e.2 = v)) := by
    apply disjoint_left.mpr
    intro e he hf
    exact hloop e (mem_filter.mp he).1 ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
  rw [heq, card_union_of_disjoint hd]
  rfl

theorem reorient_incident {N : ℕ} (p : PairPrediction N) (e : Fin N × Fin N) (v : Fin N) :
    ((reorient p e).1 = v ∨ (reorient p e).2 = v) ↔ e.1 = v ∨ e.2 = v := by
  unfold reorient; split_ifs <;> simp [or_comm]

theorem relabelled_incident {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (p : PairPrediction N) (v : Fin N) :
    incidentArcs (relabelled entry p).arcs v = (incidentArcs entry.arcs v).image (reorient p) := by
  ext e
  simp only [incidentArcs, relabelled, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hv⟩
    exact ⟨f, ⟨hf, (reorient_incident p f v).mp hv⟩, rfl⟩
  · rintro ⟨f, ⟨hf, hv⟩, rfl⟩
    exact ⟨⟨f, hf, rfl⟩, (reorient_incident p f v).mpr hv⟩

theorem relabelled_degree {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (p : PairPrediction N) (v : Fin N) : arcDegree (relabelled entry p).arcs v = arcDegree entry.arcs v := by
  rw [← incidentArcs_card _ v (fun _ he => ((relabelled entry p).legal he).ne), relabelled_incident]
  rw [card_image_of_injOn (show Set.InjOn (reorient p) (incidentArcs entry.arcs v) from
    (reorient_injOn entry p).mono (filter_subset _ _))]
  exact incidentArcs_card _ v (fun _ he => (entry.legal he).ne)

end GeneralizedSorting
