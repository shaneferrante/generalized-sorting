import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# MODEL-001: known graph and hidden total order

The public input contains only the graph. The hidden rank permutation is
specification data: no eventual algorithm is allowed to take it as input.
The promise supplies every consecutive-rank edge. Empty graphs at n = 0 are
permitted by the definitions; the target theorem will quantify over n ≥ 1.
-/

namespace GeneralizedSorting

abbrev Input (n : ℕ) := SimpleGraph (Fin n)

/-- A partial predicted orientation of allowed edges; cycles are permitted. -/
structure PredictedEdges {n : ℕ} (G : Input n) where
  arcs : Finset (Fin n × Fin n)
  legal : ∀ {u v}, (u, v) ∈ arcs → G.Adj u v
  asymmetric : ∀ {u v}, (u, v) ∈ arcs → (v, u) ∉ arcs

structure HiddenOrder {n : ℕ} (G : Input n) where
  rank : Equiv.Perm (Fin n)
  consecutive : ∀ u v, (rank u).val + 1 = (rank v).val → G.Adj u v

def HiddenOrder.Before {n : ℕ} {G : Input n} (h : HiddenOrder G)
    (u v : Fin n) : Prop := h.rank u < h.rank v

instance {n : ℕ} {G : Input n} (h : HiddenOrder G) : DecidableRel h.Before :=
  fun u v => inferInstanceAs (Decidable (h.rank u < h.rank v))

theorem HiddenOrder.before_trans {n : ℕ} {G : Input n} (h : HiddenOrder G)
    {u v w : Fin n} (huv : h.Before u v) (hvw : h.Before v w) :
    h.Before u w := lt_trans huv hvw

theorem HiddenOrder.before_asymm {n : ℕ} {G : Input n} (h : HiddenOrder G)
    {u v : Fin n} (huv : h.Before u v) : ¬ h.Before v u := lt_asymm huv

/-- A legal query has a proof that its endpoints form a public graph edge. -/
structure Query {n : ℕ} (G : Input n) where
  tail : Fin n
  head : Fin n
  allowed : G.Adj tail head

/-- Specification of a true oracle response; not a public-input computation. -/
def Query.answer {n : ℕ} {G : Input n} (q : Query G) (h : HiddenOrder G) : Bool :=
  decide (h.rank q.tail < h.rank q.head)

theorem Query.answer_spec {n : ℕ} {G : Input n} (q : Query G) (h : HiddenOrder G) :
    q.answer h = true ↔ h.Before q.tail q.head := by
  simp [Query.answer, HiddenOrder.Before]

end GeneralizedSorting
