import GeneralizedSorting.Witness
import Mathlib.Data.List.FinRange

/-!
# Executable finite peeling

Scanning all n² ordered vertex pairs gives a deterministic choice of a bad
edge. Recursion has explicit initial fuel |P|. The definition never inspects
the hidden order or makes an edge-direction query. Its full machine-time
bound and the historical four-cycle charge are separate remaining obligations.
-/

namespace GeneralizedSorting

def allPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v)))

@[simp] theorem mem_allPairs {n : ℕ} (e : Fin n × Fin n) : e ∈ allPairs n := by
  rcases e with ⟨u, v⟩
  simp [allPairs]

def chooseBad {n : ℕ} (P : Finset (Fin n × Fin n)) (T : ℕ) : Option (Fin n × Fin n) :=
  (allPairs n).find? (fun e => decide (e ∈ P ∧ (witnesses P e.1 e.2).card < T))

theorem chooseBad_some {n : ℕ} {P : Finset (Fin n × Fin n)} {T : ℕ}
    {e : Fin n × Fin n} (h : chooseBad P T = some e) :
    e ∈ P ∧ (witnesses P e.1 e.2).card < T := by
  have hh := List.find?_some h
  simpa using hh

theorem chooseBad_none {n : ℕ} {P : Finset (Fin n × Fin n)} {T : ℕ}
    (h : chooseBad P T = none) :
    ∀ e ∈ P, T ≤ (witnesses P e.1 e.2).card := by
  intro e he
  have hh := List.find?_eq_none.mp h e (mem_allPairs e)
  simpa [he] using hh

def peelFuel {n : ℕ} (T : ℕ) : ℕ → Finset (Fin n × Fin n) →
    Finset (Fin n × Fin n) × Finset (Fin n × Fin n)
  | 0, P => (P, ∅)
  | fuel + 1, P =>
      match chooseBad P T with
      | none => (P, ∅)
      | some e =>
          let result := peelFuel T fuel (P.erase e)
          (result.1, insert e result.2)

def peel {n : ℕ} (P : Finset (Fin n × Fin n)) (T : ℕ) := peelFuel T P.card P

theorem peelFuel_partition {n : ℕ} (T fuel : ℕ) (P : Finset (Fin n × Fin n)) :
    (peelFuel T fuel P).1 ∪ (peelFuel T fuel P).2 = P := by
  induction fuel generalizing P with
  | zero => simp [peelFuel]
  | succ fuel ih =>
    cases hc : chooseBad P T with
    | none => simp [peelFuel, hc]
    | some e =>
      have he := (chooseBad_some hc).1
      simp only [peelFuel, hc]
      rw [Finset.union_insert, ih]
      exact Finset.insert_erase he

theorem peelFuel_core {n : ℕ} (T fuel : ℕ) (P : Finset (Fin n × Fin n))
    (enough : P.card ≤ fuel) :
    ∀ e ∈ (peelFuel T fuel P).1,
      T ≤ (witnesses (peelFuel T fuel P).1 e.1 e.2).card := by
  induction fuel generalizing P with
  | zero =>
    have hp : P = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [peelFuel, hp]
  | succ fuel ih =>
    cases hc : chooseBad P T with
    | none => simpa [peelFuel, hc] using chooseBad_none hc
    | some e =>
      have he := (chooseBad_some hc).1
      have hsmall : (P.erase e).card ≤ fuel := by
        rw [Finset.card_erase_of_mem he]
        omega
      simpa [peelFuel, hc] using ih (P.erase e) hsmall

theorem peelFuel_disjoint {n : ℕ} (T fuel : ℕ) (P : Finset (Fin n × Fin n)) :
    Disjoint (peelFuel T fuel P).1 (peelFuel T fuel P).2 := by
  induction fuel generalizing P with
  | zero => simp [peelFuel]
  | succ fuel ih =>
    cases hc : chooseBad P T with
    | none => simp [peelFuel, hc]
    | some e =>
      simp only [peelFuel, hc, Finset.disjoint_insert_right]
      refine ⟨?_, ih (P.erase e)⟩
      intro he
      have hu := Finset.mem_union_left (peelFuel T fuel (P.erase e)).2 he
      rw [peelFuel_partition] at hu
      exact (Finset.notMem_erase e P) hu

/-- Every nonempty subgraph of a peeled set has an edge below the threshold. -/
def IsPeelable {n : ℕ} (P : Finset (Fin n × Fin n)) (T : ℕ) : Prop :=
  ∀ S ⊆ P, S.Nonempty → ∃ e ∈ S, (witnesses S e.1 e.2).card < T

theorem peelFuel_peelable {n : ℕ} (T fuel : ℕ) (P : Finset (Fin n × Fin n)) :
    IsPeelable (peelFuel T fuel P).2 T := by
  induction fuel generalizing P with
  | zero =>
    intro S hS hne
    simp only [peelFuel] at hS
    have hs : S = ∅ := Finset.subset_empty.mp hS
    simp [hs] at hne
  | succ fuel ih =>
    cases hc : chooseBad P T with
    | none =>
      intro S hS hne
      simp only [peelFuel, hc] at hS
      have hs : S = ∅ := Finset.subset_empty.mp hS
      simp [hs] at hne
    | some e =>
      intro S hS hne
      have hS0 := hS
      simp only [peelFuel, hc] at hS
      by_cases heS : e ∈ S
      · have hSP : S ⊆ P := by
          intro x hx
          have hu := Finset.mem_union_right (peelFuel T (fuel + 1) P).1 (hS0 hx)
          rw [peelFuel_partition] at hu
          exact hu
        exact ⟨e, heS, lt_of_le_of_lt
          (Finset.card_le_card (witnesses_mono hSP e.1 e.2)) (chooseBad_some hc).2⟩
      · apply ih (P.erase e) S ?_ hne
        intro x hx
        have hh := Finset.mem_insert.mp (hS hx)
        rcases hh with hxe | hchild
        · exact False.elim (heS (hxe ▸ hx))
        · exact hchild

theorem peel_partition {n : ℕ} (P : Finset (Fin n × Fin n)) (T : ℕ) :
    (peel P T).1 ∪ (peel P T).2 = P := peelFuel_partition T P.card P

theorem peel_core {n : ℕ} (P : Finset (Fin n × Fin n)) (T : ℕ) :
    ∀ e ∈ (peel P T).1, T ≤ (witnesses (peel P T).1 e.1 e.2).card :=
  peelFuel_core T P.card P (Nat.le_refl _)

theorem peel_disjoint {n : ℕ} (P : Finset (Fin n × Fin n)) (T : ℕ) :
    Disjoint (peel P T).1 (peel P T).2 := peelFuel_disjoint T P.card P

theorem peel_peelable {n : ℕ} (P : Finset (Fin n × Fin n)) (T : ℕ) :
    IsPeelable (peel P T).2 T := peelFuel_peelable T P.card P

end GeneralizedSorting
