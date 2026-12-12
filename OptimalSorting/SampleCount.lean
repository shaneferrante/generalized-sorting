import OptimalSorting.Traversal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OptimalSorting.SampleCount
open Finset

abbrev Roles := Bool × Bool
abbrev Tape (m : ℕ) (α : Type*) := Fin m → α

section Counting
variable {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}

/-- A box fixes retained draws and requires every other draw to land in C. -/
def box (s : Finset (Fin m)) (v : s → α) (C : Finset α) : Finset (Tape m α) :=
  Fintype.piFinset fun i => if h : i ∈ s then {v ⟨i,h⟩} else C

omit [Fintype α] [DecidableEq α] in
theorem box_card (s : Finset (Fin m)) (v : s → α) (C : Finset α) :
    (box s v C).card = C.card ^ (m - s.card) := by
  rw [box, Fintype.card_piFinset]
  calc
    _ = ∏ i : Fin m, if i ∈ sᶜ then C.card else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i ∈ s <;> simp [h]
    _ = _ := by rw [Finset.prod_ite_mem]; simp [Finset.card_compl]

/-- For each description choose the guaranteed cover from its retained values alone. -/
def compatible (s : Finset (Fin m)) (D : (s → α) → Finset α) (b : ℕ) :
    Finset (Tape m α) :=
  univ.biUnion fun v : s → α => if (D v).card ≤ b then box s v (D v) else ∅

theorem compatible_card (s : Finset (Fin m)) (D : (s → α) → Finset α) (b : ℕ) :
    (compatible s D b).card ≤ (Fintype.card α)^s.card * b^(m-s.card) := by
  calc
    _ ≤ ∑ v : s → α, (if (D v).card ≤ b then box s v (D v) else ∅).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _v : s → α, b^(m-s.card) := by
      apply Finset.sum_le_sum
      intro v _
      split
      next h => rw [box_card]; exact Nat.pow_le_pow_left h _
      next => simp
    _ = _ := by simp

def fits (D : (s : Finset (Fin m)) → (s → Roles) → (s → α) → Finset α) (k b : ℕ) :
    Finset (Tape m α) :=
  (univ.powersetCard k).biUnion fun s =>
    univ.biUnion fun r : s → Roles => compatible s (D s r) b

theorem fits_card (D : (s : Finset (Fin m)) → (s → Roles) → (s → α) → Finset α) (k b : ℕ) :
    (fits D k b).card ≤ m.choose k * 4^k * (Fintype.card α)^k * b^(m-k) := by
  let c := (Fintype.card α)^k * b^(m-k)
  calc
    _ ≤ ∑ s ∈ univ.powersetCard k, (univ.biUnion fun r : s → Roles => compatible s (D s r) b).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ (univ : Finset (Fin m)).powersetCard k, 4^k * c := by
      apply Finset.sum_le_sum
      intro s hs
      have he := (Finset.mem_powersetCard.mp hs).2
      calc
        _ ≤ ∑ r : s → Roles, (compatible s (D s r) b).card := Finset.card_biUnion_le
        _ ≤ ∑ _r : s → Roles, c := Finset.sum_le_sum fun r _ =>
          (compatible_card s (D s r) b).trans_eq (by simp [c, he])
        _ = _ := by simp [Roles, he]
    _ = _ := by simp [Finset.card_powersetCard, c, Nat.mul_assoc]

end Counting

variable (g : Search) (E : Finset ℕ) {m : ℕ}

def observed (w : Tape m E) : Finset ℕ := univ.image fun j => (w j).val

def populationCover (S : Finset ℕ) (ys : List ℕ) : Finset E :=
  univ.filter fun e => g.Covered S ys (g.row e.val) (g.col e.val)

def decoder (s : Finset (Fin m)) (r : s → Roles) (v : s → E) : Finset E :=
  let A := (univ.filter fun j => (r j).1 = true).image fun j => (v j).val
  let B := (univ.filter fun j => (r j).2 = true).image fun j => (v j).val
  populationCover g E (A.image g.col) (g.decode A B)

def output (w : Tape m E) : Finset E := populationCover g E (g.selected (observed E w))
  (g.canonical (g.selected (observed E w)) (observed E w))

theorem encode_roles (w : Tape m E) (A B : Finset ℕ) (hI : A ∪ B ⊆ observed E w)
    (k : ℕ) (hk : (A ∪ B).card ≤ k) (hkm : k ≤ m) :
    ∃ (s : Finset (Fin m)) (r : s → Roles), s.card = k ∧
      decoder g E s r (fun j => w j.val) = populationCover g E (A.image g.col) (g.decode A B) := by
  classical
  let D := A ∪ B
  have hex (e) (he : e ∈ D) : ∃ j : Fin m, (w j).val = e := by
    simpa [observed] using hI he
  let pos : D → Fin m := fun e => (hex e e.property).choose
  have hpos (e : D) : (w (pos e)).val = e.val := (hex e e.property).choose_spec
  let T := univ.image pos
  have hc : T.card ≤ k := (Finset.card_image_le.trans
    (by simpa [D] using hk : (univ : Finset D).card ≤ k))
  obtain ⟨s, hTs, _, hs⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ T) hc (by simpa using hkm)
  let r : s → Roles := fun j => (decide ((w j.val).val ∈ A), decide ((w j.val).val ∈ B))
  have himage (H : Finset ℕ) (hH : H ⊆ D) :
      ((univ : Finset s).filter fun j => decide ((w j.val).val ∈ H) = true).image
          (fun j => (w j.val).val) = H := by
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro he
      let d : D := ⟨e, hH he⟩
      have hj : pos d ∈ s := hTs (Finset.mem_image_of_mem _ (Finset.mem_univ d))
      exact ⟨⟨pos d, hj⟩, (hpos d).symm ▸ he, hpos d⟩
  refine ⟨s, r, hs, ?_⟩
  simp only [decoder, r, himage A Finset.subset_union_left, himage B Finset.subset_union_right]

/-- Conditional on m iid uniform eligible witnesses, this counts precisely the bad completed
tapes (small cover and at most K selections). Division by |E|^m gives their probability.
Padding a short description to 2K positions costs one additional role for an unused position. -/
theorem search_tail_count (leftRank rightRank : ℕ → ℕ)
    (hbad : ∀ i ∈ E, rightRank (g.col i) < leftRank (g.row i))
    (hgood : ∀ u y, u ∈ g.good y → leftRank u < rightRank y)
    (hreal : ∀ i ∈ E, g.row i ∈ g.neighbors (g.col i)) (K b : ℕ) (hm : 2*K ≤ m) :
    (univ.filter fun w : Tape m E =>
      (g.selected (observed E w)).card ≤ K ∧ (output g E w).card ≤ b).card ≤
      m.choose (2*K) * 4^(2*K) * E.card^(2*K) * b^(m-2*K) := by
  classical
  apply le_trans (Finset.card_le_card (t := fits (decoder g E) (2*K) b) ?_)
  · simpa using fits_card (decoder g E (m := m)) (2*K) b
  intro w hw
  obtain ⟨hK, hb⟩ := (Finset.mem_filter.mp hw).2
  have hIE : observed E w ⊆ E := by
    intro e he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    exact (w j).property
  obtain ⟨hcov, A, B, hsub, hc, hsame⟩ := g.search_compresses_and_covers (observed E w)
    leftRank rightRank (fun i hi => hbad i (hIE hi)) hgood (fun i hi => hreal i (hIE hi))
  obtain ⟨s,r,hs,hd⟩ := encode_roles g E w A B hsub (2*K) (by omega) hm
  have he : decoder g E s r (fun j => w j.val) = output g E w := by
    rw [hd]
    ext e
    simp only [output, populationCover, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hsame _ _).symm
  apply Finset.mem_biUnion.mpr
  refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩, Finset.mem_biUnion.mpr
    ⟨r, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨fun j => w j.val, Finset.mem_univ _, ?_⟩⟩⟩
  rw [he, if_pos hb]
  apply Fintype.mem_piFinset.mpr
  intro j
  split
  next => simp
  next =>
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩

end OptimalSorting.SampleCount
