import GeneralizedSorting.RepairCredit
import GeneralizedSorting.ArcIndex

namespace GeneralizedSorting
open Finset
open scoped BigOperators

theorem incoming_card_sum {N : ℕ} (A : Finset (Fin N × Fin N)) :
    (∑ u : Fin N, (univ.filter (fun v => (v, u) ∈ A)).card) = A.card := by
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm, ← Fintype.sum_prod_type (fun e : Fin N × Fin N => if e ∈ A then (1 : ℕ) else 0)]
  simp

def correctIncomingTotal {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G) : ℕ :=
  ∑ u, (correctIncoming P h u).card

theorem repairInitial_remainingTotal {N : ℕ} {G : Input N} (P : PredictedEdges G) :
    remainingTotal (repairInitial P) = P.arcs.card :=
  incoming_card_sum P.arcs

theorem correctIncomingTotal_le {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s) : correctIncomingTotal P h ≤ remainingTotal s :=
  sum_le_sum (fun u _ => card_le_card (hs.correct_sub u))

theorem correctIncomingTotal_errors {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G) :
    correctIncomingTotal P h + (arcErrors h P.arcs).card = P.arcs.card := by
  have he : correctIncomingTotal P h = (P.arcs.filter (fun e => h.Before e.1 e.2)).card := by
    rw [← incoming_card_sum]
    simp [correctIncomingTotal, correctIncoming]
  rw [he]
  exact filter_card_add_filter_neg_card_eq_card _

/-- Across any invariant endpoint, at most the initially wrong predictions can
have been removed. This supplies the error budget after telescoping credits. -/
theorem repair_removed_le_errors {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s) :
    remainingTotal (repairInitial P) ≤ remainingTotal s + (arcErrors h P.arcs).card := by
  rw [repairInitial_remainingTotal, ← correctIncomingTotal_errors P h]
  exact Nat.add_le_add_right (correctIncomingTotal_le P h s hs) _

end GeneralizedSorting
