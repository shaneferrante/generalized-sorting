import GeneralizedSorting.Model
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Four-cycle witness inference

The ordered pair (a,b) identifies the opposite edge uniquely. Membership in
`witnesses P u v` asserts that all three supporting/opposite predictions exist.
The center's inversion is supplied as a true relation, not read by an algorithm.
-/

namespace GeneralizedSorting

variable {V : Type*} [DecidableEq V]

def witnesses (P : Finset (V × V)) (u v : V) : Finset (V × V) :=
  P.filter (fun ab => ab.1 ≠ u ∧ ab.2 ≠ v ∧ (u, ab.2) ∈ P ∧ (ab.1, v) ∈ P)

@[simp] theorem mem_witnesses {P : Finset (V × V)} {u v a b : V} :
    (a, b) ∈ witnesses P u v ↔
      (a, b) ∈ P ∧ a ≠ u ∧ b ≠ v ∧ (u, b) ∈ P ∧ (a, v) ∈ P := by
  simp [witnesses]

theorem witnesses_mono {P Q : Finset (V × V)} (hpq : P ⊆ Q) (u v : V) :
    witnesses P u v ⊆ witnesses Q u v := by
  rintro ⟨a, b⟩ hab
  obtain ⟨hab, hau, hbv, hub, hav⟩ := mem_witnesses.mp hab
  exact mem_witnesses.mpr ⟨hpq hab, hau, hbv, hpq hub, hpq hav⟩

/-- The rectangle really has four distinct graph vertices. -/
theorem witness_distinct {n : ℕ} {G : Input n} (P : PredictedEdges G)
    {u v a b : Fin n} (center : (u, v) ∈ P.arcs)
    (hab : (a, b) ∈ witnesses P.arcs u v) :
    u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b ∧ a ≠ b := by
  obtain ⟨hab, hau, hbv, hub, hav⟩ := mem_witnesses.mp hab
  exact ⟨(P.legal center).ne, hau.symm, (P.legal hub).ne,
    (P.legal hav).ne.symm, hbv.symm, (P.legal hab).ne⟩

/-- The center is predicted u→v but actually v<u. Two correct side
predictions certify a<b, hence the opposite edge's predicted direction. -/
theorem witness_inference {n : ℕ} {G : Input n} (h : HiddenOrder G)
    {u v a b : Fin n} (center : h.Before v u)
    (left : h.Before a v) (right : h.Before u b) : h.Before a b :=
  h.before_trans (h.before_trans left center) right

/-- A failed inferred conclusion requires an error on at least one side. -/
theorem witness_bad_side {n : ℕ} {G : Input n} (h : HiddenOrder G)
    {u v a b : Fin n} (center : h.Before v u) (bad : ¬ h.Before a b) :
    ¬ h.Before a v ∨ ¬ h.Before u b := by
  by_cases hl : h.Before a v
  · exact Or.inr (fun hr => bad (witness_inference h center hl hr))
  · exact Or.inl hl

def outNeighbors [Fintype V] (P : Finset (V × V)) (u : V) : Finset V :=
  Finset.univ.filter (fun b => (u, b) ∈ P)

def inNeighbors [Fintype V] (P : Finset (V × V)) (v : V) : Finset V :=
  Finset.univ.filter (fun a => (a, v) ∈ P)

def badIn {n : ℕ} {G : Input n} (h : HiddenOrder G)
    (P : Finset (Fin n × Fin n)) (v : Fin n) : Finset (Fin n) :=
  (inNeighbors P v).filter (fun a => ¬ h.Before a v)

def badOut {n : ℕ} {G : Input n} (h : HiddenOrder G)
    (P : Finset (Fin n × Fin n)) (u : Fin n) : Finset (Fin n) :=
  (outNeighbors P u).filter (fun b => ¬ h.Before u b)

/-- Opposite edges certified using two correct sides of an inverted center. -/
def certifiedWitnesses {n : ℕ} {G : Input n} (h : HiddenOrder G)
    (P : Finset (Fin n × Fin n)) (u v : Fin n) : Finset (Fin n × Fin n) :=
  (witnesses P u v).filter (fun ab => h.Before ab.1 v ∧ h.Before u ab.2)

theorem certifiedWitnesses_sound {n : ℕ} {G : Input n} (h : HiddenOrder G)
    {P : Finset (Fin n × Fin n)} {u v a b : Fin n}
    (center : h.Before v u) (hab : (a, b) ∈ certifiedWitnesses h P u v) :
    h.Before a b := by
  obtain ⟨_, hl, hr⟩ := Finset.mem_filter.mp hab
  exact witness_inference h center hl hr

/-- Every witness is either retained or charged to an erroneous side. -/
theorem witnesses_cover {n : ℕ} {G : Input n} (h : HiddenOrder G)
    (P : Finset (Fin n × Fin n)) (u v : Fin n) :
    witnesses P u v ⊆ certifiedWitnesses h P u v ∪
      ((badIn h P v ×ˢ outNeighbors P u) ∪
       (inNeighbors P v ×ˢ badOut h P u)) := by
  rintro ⟨a, b⟩ hab
  obtain ⟨_, _, _, hub, hav⟩ := mem_witnesses.mp hab
  by_cases hl : h.Before a v
  · by_cases hr : h.Before u b
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hab, hl, hr⟩))
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_union.mpr
      right
      simp [inNeighbors, badOut, outNeighbors, hav, hub, hr]
  · apply Finset.mem_union.mpr
    right
    apply Finset.mem_union.mpr
    left
    simp [badIn, inNeighbors, outNeighbors, hav, hub, hl]

/-- The robust witness count. Multiplicities are handled by Cartesian products;
the retained elements themselves are distinct opposite ordered edges. -/
theorem witnesses_card_le {n : ℕ} {G : Input n} (h : HiddenOrder G)
    (P : Finset (Fin n × Fin n)) (u v : Fin n) :
    (witnesses P u v).card ≤ (certifiedWitnesses h P u v).card +
      (badIn h P v).card * (outNeighbors P u).card +
      (inNeighbors P v).card * (badOut h P u).card := by
  calc
    (witnesses P u v).card ≤
        (certifiedWitnesses h P u v ∪
          ((badIn h P v ×ˢ outNeighbors P u) ∪
           (inNeighbors P v ×ˢ badOut h P u))).card :=
      Finset.card_le_card (witnesses_cover h P u v)
    _ ≤ (certifiedWitnesses h P u v).card +
        ((badIn h P v ×ˢ outNeighbors P u) ∪
         (inNeighbors P v ×ˢ badOut h P u)).card := Finset.card_union_le _ _
    _ ≤ (certifiedWitnesses h P u v).card +
        ((badIn h P v ×ˢ outNeighbors P u).card +
         (inNeighbors P v ×ˢ badOut h P u).card) :=
      Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ = _ := by simp [Finset.card_product, Nat.add_assoc]

/-- Integer form of the gain T/2, without rounding or division conventions. -/
theorem certifiedWitnesses_half {n : ℕ} {G : Input n} (h : HiddenOrder G)
    (P : Finset (Fin n × Fin n)) (u v : Fin n) (T : ℕ)
    (many : T ≤ (witnesses P u v).card)
    (few : 2 * ((badIn h P v).card * (outNeighbors P u).card +
      (inNeighbors P v).card * (badOut h P u).card) ≤ T) :
    T ≤ 2 * (certifiedWitnesses h P u v).card := by
  have bound := witnesses_card_le h P u v
  omega

end GeneralizedSorting
