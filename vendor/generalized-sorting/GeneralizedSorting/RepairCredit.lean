import GeneralizedSorting.RepairRemaining
import GeneralizedSorting.FiniteCostLaw

namespace GeneralizedSorting
open Finset
open scoped BigOperators

def repairMarks {N : ℕ} (s t : RepairState N) : ℕ :=
  (univ.filter (fun u => repairMark s t u = true)).card

theorem repairMarks_zero_iff {N : ℕ} (s t : RepairState N) :
    repairMarks s t = 0 ↔ s.certificates = t.certificates := by
  simp only [repairMarks, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left]
  constructor
  · intro hh
    funext u
    have he : ¬repairMark s t u = true := hh (x := u)
    simpa [repairMark] using he
  · intro he u
    simp [repairMark, he]

/-- Every successful actual step earns a unit from candidate deletion, vertex
acceptance, or a certificate change. Strict progress supplies the disjunction;
monotonicity makes the inequality suitable for telescoping. -/
theorem repairStep_credit {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (out : RepairState N)
    (ho : some out ∈ ((repairStep P trials s).law (fun q => q.answer h)).support) :
    remainingTotal out + s.processed.card + 1 ≤
      remainingTotal s + out.processed.card + repairMarks s out := by
  have hm := repairStep_monotone P h trials s hs out ho
  have ha := card_le_card hm.1
  have ht := remainingTotal_mono s out hm.2
  by_cases hmark : repairMarks s out = 0
  · have hc := (repairMarks_zero_iff s out).mp hmark
    by_cases hac : s.processed.card = out.processed.card
    · have heA : s.processed = out.processed := eq_of_subset_of_card_le hm.1 hac.ge
      have heE := repairEligible_equal P h s out hs (repairStep_support P h trials s hs out ho)
        hcover heA hc
      have hp := repairStep_progress P h trials s hs hcover out ho
      simp only [repairPotential, heA, heE] at hp
      omega
    · omega
  · omega

theorem repairStep_cost_credit {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (out : RepairState N) (q : ℕ)
    (ho : (some out, q) ∈ ((repairStep P trials s).costLaw (fun q => q.answer h)).support) :
    q + 2 * remainingTotal out + 2 * s.processed.card ≤
      2 * remainingTotal s + 2 * out.processed.card + 2 * repairMarks s out := by
  have hq := ((repairStep P trials s).costLaw_bound (fun q => q.answer h) (some out, q) ho).trans
    (repairStep_queries P trials s)
  have hv : some out ∈ ((repairStep P trials s).law (fun q => q.answer h)).support := by
    rw [← QueryProgram.costLaw_value]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(some out, q), ho, rfl⟩
  have hc := repairStep_credit P h trials s hs hcover out hv
  omega

end GeneralizedSorting
