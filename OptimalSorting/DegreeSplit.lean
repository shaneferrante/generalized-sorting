import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Public vertex copies for a fixed original-identifier ordering of the incidences.
Restriction and transposition can retain these identifiers without splitting again. -/
namespace OptimalSorting.DegreeSplit
open Finset

def fiber (F : Finset ℕ) (vertex : ℕ → ℕ) (v : ℕ) := F.filter (vertex · = v)

def position (F : Finset ℕ) (vertex : ℕ → ℕ) (i : ℕ) :=
  ((fiber F vertex (vertex i)).sort (· ≤ ·)).idxOf i

def copy (F : Finset ℕ) (vertex : ℕ → ℕ) (D i : ℕ) :=
  Nat.pair (vertex i) (position F vertex i / D)

theorem pos_lt {F : Finset ℕ} (vertex : ℕ → ℕ) {i : ℕ} (hi : i ∈ F) :
    position F vertex i < (fiber F vertex (vertex i)).card := by
  have h : i ∈ (fiber F vertex (vertex i)).sort (· ≤ ·) := by simp [fiber,hi]
  simpa [position] using List.idxOf_lt_length_iff.mpr h

theorem pos_inj {F : Finset ℕ} (vertex : ℕ → ℕ) {i j : ℕ} (hi : i ∈ F) (hj : j ∈ F)
    (hv : vertex i = vertex j) (hp : position F vertex i = position F vertex j) : i = j := by
  unfold position at hp
  rw [hv] at hp
  apply (List.idxOf_inj (l := (fiber F vertex (vertex j)).sort (· ≤ ·)) _ _).mp hp
  · simp [fiber,hv,hi]
  · simp [fiber,hj]

/-- Inside one copy, the remainder modulo D is an injective slot number. -/
theorem slot_inj {F : Finset ℕ} (vertex : ℕ → ℕ) (D : ℕ) {i j : ℕ}
    (hi : i ∈ F) (hj : j ∈ F) (hs : copy F vertex D i = copy F vertex D j)
    (hr : position F vertex i % D = position F vertex j % D) : i = j := by
  obtain ⟨hv,hd⟩ := Nat.pair_eq_pair.mp hs
  apply pos_inj vertex hi hj hv
  rw [← Nat.mod_add_div (position F vertex i) D, hr, hd, Nat.mod_add_div]

theorem degree_le (F R : Finset ℕ) (hR : R ⊆ F) (vertex : ℕ → ℕ) {D : ℕ} (hD : 0 < D)
    (y : ℕ) : (R.filter (copy F vertex D · = y)).card ≤ D := by
  let U := R.filter (copy F vertex D · = y)
  calc
    U.card ≤ (range D).card := card_le_card_of_injOn (fun i => position F vertex i % D)
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ hD)) (by
        intro i hi j hj he
        obtain ⟨hi,hic⟩ := mem_filter.mp hi
        obtain ⟨hj,hjc⟩ := mem_filter.mp hj
        exact slot_inj vertex D (hR hi) (hR hj) (hic.trans hjc.symm) he)
    _ = _ := card_range _

/-- A side uses at most n+floor(f/D) copies. The estimate also applies to every
remainder obtained by blanking slots while retaining the original copies. -/
theorem copies_le (F R : Finset ℕ) (hR : R ⊆ F) (vertex : ℕ → ℕ) (n D : ℕ)
    (hn : ∀ i ∈ F, vertex i < n) (hD : 0 < D) :
    (R.image (copy F vertex D)).card ≤ n+F.card/D := by
  let V := range n
  let k := fun v => (fiber F vertex v).card / D
  let bins := fun v => (range (k v + 1)).image (Nat.pair v)
  have hs : R.image (copy F vertex D) ⊆ V.biUnion bins := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    refine mem_biUnion.mpr ⟨vertex i,mem_range.mpr (hn i (hR hi)),mem_image.mpr ⟨_,?_,rfl⟩⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (pos_lt vertex (hR hi)).le))
  have hsum : ∑ v ∈ V, (fiber F vertex v).card = F.card :=
    (card_eq_sum_card_fiberwise (s := F) (t := V) (f := vertex)
      (fun i hi => mem_range.mpr (hn i hi))).symm
  have hk : (∑ v ∈ V, k v) ≤ F.card/D := (Nat.le_div_iff_mul_le hD).mpr (by
    rw [Finset.sum_mul,← hsum]
    exact sum_le_sum fun v _ => Nat.div_mul_le_self _ _)
  calc
    _ ≤ (V.biUnion bins).card := card_le_card hs
    _ ≤ ∑ v ∈ V, (bins v).card := card_biUnion_le
    _ ≤ ∑ v ∈ V, (k v+1) := sum_le_sum fun v _ =>
      (card_image_le.trans_eq (card_range _))
    _ = n + ∑ v ∈ V, k v := by simp [V,sum_add_distrib,Nat.add_comm]
    _ ≤ _ := Nat.add_le_add_left hk n

theorem copies_le_two_n (F R : Finset ℕ) (hR : R ⊆ F) (vertex : ℕ → ℕ) (n D : ℕ)
    (hn : ∀ i ∈ F, vertex i < n) (hD : 0 < D) (hsize : F.card ≤ n*D) :
    (R.image (copy F vertex D)).card ≤ 2*n := by
  have hd : F.card / D ≤ n := (Nat.div_le_div_right hsize).trans_eq (Nat.mul_div_cancel n hD)
  have hh := copies_le F R hR vertex n D hn hD
  omega

end OptimalSorting.DegreeSplit
