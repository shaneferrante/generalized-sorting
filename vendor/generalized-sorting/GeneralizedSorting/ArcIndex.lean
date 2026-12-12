import GeneralizedSorting.QueryAll
import GeneralizedSorting.TestSupport

/-! Public enumeration of an arc set, with exact subset and error cardinality
bridges. Enumeration never depends on the hidden orientation.
-/

namespace GeneralizedSorting

open Finset

def arcAt {N : ℕ} (P : Finset (Fin N × Fin N)) (i : Fin P.card) : Fin N × Fin N :=
  (arcList P).get ⟨i.val, by rw [arcList_length]; exact i.isLt⟩

theorem arcAt_mem {N : ℕ} (P : Finset (Fin N × Fin N)) (i : Fin P.card) : arcAt P i ∈ P :=
  (mem_arcList P _).mp (List.get_mem _ _)

theorem arcAt_injective {N : ℕ} (P : Finset (Fin N × Fin N)) : Function.Injective (arcAt P) := by
  intro i j he
  have hn : (arcList P).Nodup := (allPairs_nodup N).filter _
  have hi := (List.nodup_iff_injective_get.mp hn) he
  exact Fin.ext (congrArg (fun x : Fin (arcList P).length => x.val) hi)

theorem arcAt_surjective {N : ℕ} (P : Finset (Fin N × Fin N)) {e : Fin N × Fin N} (he : e ∈ P) :
    ∃ i, arcAt P i = e := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((mem_arcList P e).mpr he)
  exact ⟨⟨i.val, by simpa [arcList_length] using i.isLt⟩, hi⟩

def entryQuery {N : ℕ} {G : Input N} (entry : PredictedEdges G) (i : Fin entry.arcs.card) : Query G :=
  ⟨(arcAt entry.arcs i).1, (arcAt entry.arcs i).2, entry.legal (arcAt_mem entry.arcs i)⟩

def arcIndices {N : ℕ} (P S : Finset (Fin N × Fin N)) : Finset (Fin P.card) :=
  univ.filter (fun i => arcAt P i ∈ S)

@[simp] theorem mem_arcIndices {N : ℕ} (P S : Finset (Fin N × Fin N)) (i : Fin P.card) :
    i ∈ arcIndices P S ↔ arcAt P i ∈ S := by simp [arcIndices]

theorem arcIndices_card {N : ℕ} (P S : Finset (Fin N × Fin N)) (hS : S ⊆ P) :
    (arcIndices P S).card = S.card := by
  apply card_bij (fun i _ => arcAt P i)
  · intro i hi; exact (mem_arcIndices P S i).mp hi
  · intro i _ j _ he; exact arcAt_injective P he
  · intro e he
    obtain ⟨i, hi⟩ := arcAt_surjective P (hS he)
    exact ⟨i, (mem_arcIndices P S i).mpr (hi ▸ he), hi⟩

def arcErrors {N : ℕ} {G : Input N} (h : HiddenOrder G) (P : Finset (Fin N × Fin N)) :=
  P.filter (fun e => ¬h.Before e.1 e.2)

theorem indexed_arc_errors {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (S : Finset (Fin N × Fin N)) (hS : S ⊆ entry.arcs) (h : HiddenOrder G) :
    (disagreements (arcIndices entry.arcs S) (fun _ => true) (fun i => (entryQuery entry i).answer h)).card =
      (arcErrors h S).card := by
  have heq : disagreements (arcIndices entry.arcs S) (fun _ => true)
      (fun i => (entryQuery entry i).answer h) = arcIndices entry.arcs (arcErrors h S) := by
    ext i
    simp [disagreements, arcIndices, arcErrors, Query.answer, entryQuery, HiddenOrder.Before]
  rw [heq]
  exact arcIndices_card _ _ ((filter_subset _ _).trans hS)

def arcTest {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (S Q : Finset (Fin N × Fin N)) (R confidence : ℕ) :=
  subsetTestProgram (entryQuery entry) (fun _ => true) Q (arcIndices entry.arcs S) R confidence

theorem arcTest_inversion {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (S Q : Finset (Fin N × Fin N)) (R confidence : ℕ) (h : HiddenOrder G)
    (output : TestOutput N entry.arcs.card)
    (ho : output ∈ ((arcTest entry S Q R confidence).law (fun q => q.answer h)).support)
    (i : Fin entry.arcs.card) (hi : output.2 = some i) :
    arcAt entry.arcs i ∈ S ∧ h.Before (arcAt entry.arcs i).2 (arcAt entry.arcs i).1 := by
  obtain ⟨samples, hmem, rfl⟩ := subsetTest_support_scan (entryQuery entry) (fun _ => true)
    (fun q => q.answer h) Q (arcIndices entry.arcs S) R confidence output ho
  obtain ⟨himem, hbad, _⟩ := scanOutcome_inversion (entryQuery entry) (fun _ => true)
    (fun q => q.answer h) samples Q i hi
  refine ⟨(mem_arcIndices _ _ _).mp (hmem i himem), ?_⟩
  have hne := h.rank.injective.ne (entryQuery entry i).allowed.ne
  have hnot : ¬ h.rank (arcAt entry.arcs i).1 < h.rank (arcAt entry.arcs i).2 := by
    simpa [Query.answer, entryQuery] using hbad
  change h.rank (arcAt entry.arcs i).2 < h.rank (arcAt entry.arcs i).1
  change h.rank (arcAt entry.arcs i).1 ≠ h.rank (arcAt entry.arcs i).2 at hne
  exact lt_of_le_of_ne (le_of_not_gt hnot) hne.symm

theorem arcTest_miss {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (S Q : Finset (Fin N × Fin N)) (R confidence : ℕ) (h : HiddenOrder G)
    (hS : S ⊆ entry.arcs) (hne : 0 < S.card) (hR : 0 < R) (hc : 0 < confidence)
    (hdensity : 2 * S.card ≤ R * (arcErrors h S).card) :
    eventProbability ((arcTest entry S Q R confidence).law (fun q => q.answer h))
      (cleanTestEvent N entry.arcs.card) ≤ (confidence : ℝ)⁻¹ := by
  apply subsetTestProgram_miss _ _ _ _ _ _ _ hR hc
  · simpa [arcIndices_card _ _ hS] using hne
  · simpa [arcIndices_card _ _ hS, indexed_arc_errors entry S hS h] using hdensity

end GeneralizedSorting
