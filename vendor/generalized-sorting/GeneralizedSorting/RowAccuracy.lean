import GeneralizedSorting.Expansion
import GeneralizedSorting.IntegerThreshold

/-! Fixed-entry row accuracy implies the robust side-error budget in every
residual core. Integer rounding of the learner parameter preserves the original
peeling thresholds and their global density estimate.
-/

namespace GeneralizedSorting

open Finset

theorem outNeighbors_card {N : ℕ} (P : Finset (Fin N × Fin N)) (u : Fin N) :
    (outNeighbors P u).card = (P.filter (fun e => e.1 = u)).card := by
  apply card_bij (fun b _ => (u, b))
  · intro b hb; exact mem_filter.mpr ⟨(mem_filter.mp hb).2, rfl⟩
  · intro a _ b _ h; exact (Prod.mk.inj h).2
  · intro e he
    obtain ⟨he, hu⟩ := mem_filter.mp he
    refine ⟨e.2, ?_, ?_⟩
    · simp [outNeighbors, ← hu, he]
    · exact Prod.ext hu.symm rfl

theorem inNeighbors_card {N : ℕ} (P : Finset (Fin N × Fin N)) (v : Fin N) :
    (inNeighbors P v).card = (P.filter (fun e => e.2 = v)).card := by
  apply card_bij (fun a _ => (a, v))
  · intro a ha; exact mem_filter.mpr ⟨(mem_filter.mp ha).2, rfl⟩
  · intro a _ b _ h; exact (Prod.mk.inj h).1
  · intro e he
    obtain ⟨he, hv⟩ := mem_filter.mp he
    refine ⟨e.1, ?_, ?_⟩
    · simp [inNeighbors, ← hv, he]
    · exact Prod.ext rfl hv.symm

theorem badIn_mono {N : ℕ} {G : Input N} (h : HiddenOrder G)
    {P E : Finset (Fin N × Fin N)} (hPE : P ⊆ E) (v : Fin N) : badIn h P v ⊆ badIn h E v := by
  intro a ha
  simpa only [badIn, inNeighbors, mem_filter, mem_univ, true_and] using
    (show (a, v) ∈ E ∧ ¬h.Before a v from ⟨hPE (mem_filter.mp (mem_filter.mp ha).1).2, (mem_filter.mp ha).2⟩)

theorem badOut_mono {N : ℕ} {G : Input N} (h : HiddenOrder G)
    {P E : Finset (Fin N × Fin N)} (hPE : P ⊆ E) (u : Fin N) : badOut h P u ⊆ badOut h E u := by
  intro b hb
  simpa only [badOut, outNeighbors, mem_filter, mem_univ, true_and] using
    (show (u, b) ∈ E ∧ ¬h.Before u b from ⟨hPE (mem_filter.mp (mem_filter.mp hb).1).2, (mem_filter.mp hb).2⟩)

def RowAccurate {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (entry : Finset (Fin N × Fin N)) (r : ℕ) : Prop :=
  ∀ v, r * ((badIn h entry v).card + (badOut h entry v).card) ≤ arcDegree entry v

theorem residual_side_error_budget {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (entry P : Finset (Fin N × Fin N)) (u v : Fin N) (r T Du Dv : ℕ)
    (hr : 0 < r) (hPE : P ⊆ entry) (hacc : RowAccurate h entry r)
    (hu : arcDegree entry u ≤ Du) (hv : arcDegree entry v ≤ Dv)
    (hT : 4 * Du * Dv ≤ r * T) :
    2 * ((badIn h P v).card * (outNeighbors P u).card +
      (inNeighbors P v).card * (badOut h P u).card) ≤ T := by
  have hbi := Nat.mul_le_mul_left r (card_le_card (badIn_mono h hPE v))
  have hbo := Nat.mul_le_mul_left r (card_le_card (badOut_mono h hPE u))
  have hav := hacc v
  have hau := hacc u
  have hri : r * (badIn h P v).card ≤ Dv := by nlinarith
  have hro : r * (badOut h P u).card ≤ Du := by nlinarith
  have ho : (outNeighbors P u).card ≤ Du := by
    rw [outNeighbors_card]
    have hm := card_le_card (filter_subset_filter (p := fun e : Fin N × Fin N => e.1 = u) hPE)
    unfold arcDegree at hu
    omega
  have hi : (inNeighbors P v).card ≤ Dv := by
    rw [inNeighbors_card]
    have hm := card_le_card (filter_subset_filter (p := fun e : Fin N × Fin N => e.2 = v) hPE)
    unfold arcDegree at hv
    omega
  have h1 := Nat.mul_le_mul hri ho
  have h2 := Nat.mul_le_mul hi hro
  have hm : r * (2 * ((badIn h P v).card * (outNeighbors P u).card +
      (inNeighbors P v).card * (badOut h P u).card)) ≤ r * T := by nlinarith
  exact Nat.le_of_mul_le_mul_left hm hr

def learnerParameter (N m : ℕ) : ℕ := (2 ^ 25 * N ^ 2) ⌈/⌉ m

theorem learnerParameter_positive (N m : ℕ) (hn : 0 < N) (hm : 0 < m) :
    0 < learnerParameter N m := by
  have h : 2 ^ 25 * N ^ 2 ≤ m * learnerParameter N m :=
    (ceilDiv_le_iff_le_mul hm).mp le_rfl
  have hp : 0 < 2 ^ 25 * N ^ 2 := by positivity
  nlinarith

theorem learnerParameter_threshold (N m i j : ℕ) (hn : 0 < N) (hm : 0 < m) :
    4 * 2 ^ i * 2 ^ j ≤ learnerParameter N m * bucketThreshold N m i j := by
  have hr : 2 ^ 25 * N ^ 2 ≤ m * learnerParameter N m :=
    (ceilDiv_le_iff_le_mul hm).mp le_rfl
  have ht : 2 ^ i * 2 ^ j * m ≤ (2 ^ 23 * N ^ 2) * bucketThreshold N m i j :=
    (ceilDiv_le_iff_le_mul (by positivity : 0 < 2 ^ 23 * N ^ 2)).mp le_rfl
  have hx := Nat.mul_le_mul_right (bucketThreshold N m i j) hr
  have he : 2 ^ 25 * N ^ 2 = 4 * (2 ^ 23 * N ^ 2) := by ring
  rw [he] at hx
  have hmul : m * (4 * 2 ^ i * 2 ^ j) ≤ m * (learnerParameter N m * bucketThreshold N m i j) := by nlinarith
  exact Nat.le_of_mul_le_mul_left hmul hm

end GeneralizedSorting
