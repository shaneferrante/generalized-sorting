import GeneralizedSorting.SupportCharge
import GeneralizedSorting.Bipartite
import GeneralizedSorting.Peeling

/-!
# Four-cycle representations and witness incidence

An ordered representation specifies two distinct rows and two distinct columns.
For any fixed incident edge there are at most four representations per opposite
edge. This factor cancels the factor four in the definition of cycle count.
-/

namespace GeneralizedSorting

variable {V : Type*} [DecidableEq V]

def rectangleEdges (z : (V × V) × (V × V)) : Finset (V × V) :=
  {(z.1.1, z.2.1), (z.1.1, z.2.2), (z.1.2, z.2.1), (z.1.2, z.2.2)}

def fromWitness (e w : V × V) (flip : Bool × Bool) : (V × V) × (V × V) :=
  ((if flip.1 then (w.1, e.1) else (e.1, w.1)),
   (if flip.2 then (w.2, e.2) else (e.2, w.2)))

theorem rectangle_reconstruct (S : Finset (V × V)) (e : V × V)
    (z : (V × V) × (V × V)) (hrow : z.1.1 ≠ z.1.2) (hcol : z.2.1 ≠ z.2.2)
    (hs : rectangleEdges z ⊆ S) (he : e ∈ rectangleEdges z) :
    ∃ w ∈ witnesses S e.1 e.2, ∃ flip : Bool × Bool, fromWitness e w flip = z := by
  rcases z with ⟨⟨u, a⟩, ⟨v, b⟩⟩
  have huv : (u, v) ∈ S := hs (by simp [rectangleEdges])
  have hub : (u, b) ∈ S := hs (by simp [rectangleEdges])
  have hav : (a, v) ∈ S := hs (by simp [rectangleEdges])
  have hab : (a, b) ∈ S := hs (by simp [rectangleEdges])
  simp only [rectangleEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with he | he | he | he <;> subst e
  · exact ⟨(a, b), mem_witnesses.mpr ⟨hab, hrow.symm, hcol.symm, hub, hav⟩,
      (false, false), rfl⟩
  · exact ⟨(a, v), mem_witnesses.mpr ⟨hav, hrow.symm, hcol, huv, hab⟩,
      (false, true), rfl⟩
  · exact ⟨(u, b), mem_witnesses.mpr ⟨hub, hrow, hcol.symm, hab, huv⟩,
      (true, false), rfl⟩
  · exact ⟨(u, v), mem_witnesses.mpr ⟨huv, hrow, hcol, hav, hub⟩,
      (true, true), rfl⟩

theorem rectangle_incidence_le (C : Finset ((V × V) × (V × V)))
    (proper : ∀ z ∈ C, z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2)
    (S : Finset (V × V)) (e : V × V) :
    supportIncidence C rectangleEdges S e ≤ 4 * (witnesses S e.1 e.2).card := by
  let domain := (Finset.univ : Finset (Bool × Bool)) ×ˢ witnesses S e.1 e.2
  have hcover : C.filter (fun z => rectangleEdges z ⊆ S ∧ e ∈ rectangleEdges z) ⊆
      domain.image (fun fw => fromWitness e fw.2 fw.1) := by
    intro z hz
    obtain ⟨hzC, hs, he⟩ := Finset.mem_filter.mp hz
    obtain ⟨hr, hc⟩ := proper z hzC
    obtain ⟨w, hw, flip, hf⟩ := rectangle_reconstruct S e z hr hc hs he
    apply Finset.mem_image.mpr
    exact ⟨(flip, w), Finset.mem_product.mpr ⟨Finset.mem_univ _, hw⟩, hf⟩
  calc
    supportIncidence C rectangleEdges S e ≤
        (domain.image (fun fw => fromWitness e fw.2 fw.1)).card := Finset.card_le_card hcover
    _ ≤ domain.card := Finset.card_image_le
    _ = 4 * (witnesses S e.1 e.2).card := by simp [domain]

def edgeMatrix [Fintype V] (P : Finset (V × V)) (u v : V) : Bool := decide ((u, v) ∈ P)

theorem cycleRepresentations_mem [Fintype V] (P : Finset (V × V))
    (z : (V × V) × (V × V)) :
    z ∈ Bipartite.cycleRepresentations (edgeMatrix P) ↔
      z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2 ∧ rectangleEdges z ⊆ P := by
  simp [Bipartite.cycleRepresentations, edgeMatrix, rectangleEdges,
    Finset.insert_subset_iff, and_assoc, and_left_comm]

theorem peelable_cycle_representations_pred_bound {n : ℕ}
    (P : Finset (Fin n × Fin n)) (T : ℕ) (hp : IsPeelable P T) :
    (Bipartite.cycleRepresentations (edgeMatrix P)).card ≤ 4 * (T - 1) * P.card := by
  apply support_historical_charge P _ rectangleEdges (4 * (T - 1))
  · intro z hz
    exact (cycleRepresentations_mem P z).mp hz |>.2.2
  · intro z _
    exact ⟨(z.1.1, z.2.1), by simp [rectangleEdges]⟩
  · intro S hS hne
    obtain ⟨e, he, hlow⟩ := hp S hS hne
    refine ⟨e, he, ?_⟩
    have hproper : ∀ z ∈ Bipartite.cycleRepresentations (edgeMatrix P),
        z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2 := by
      intro z hz
      have hz' := (cycleRepresentations_mem P z).mp hz
      exact ⟨hz'.1, hz'.2.1⟩
    exact (rectangle_incidence_le _ hproper S e).trans (by omega)

theorem peelable_cycle_representations_bound {n : ℕ}
    (P : Finset (Fin n × Fin n)) (T : ℕ) (hp : IsPeelable P T) :
    (Bipartite.cycleRepresentations (edgeMatrix P)).card ≤ 4 * T * P.card :=
  (peelable_cycle_representations_pred_bound P T hp).trans
    (Nat.mul_le_mul_right P.card (Nat.mul_le_mul_left 4 (Nat.sub_le T 1)))

theorem peelable_fourCycleCount_bound {n : ℕ}
    (P : Finset (Fin n × Fin n)) (T : ℕ) (hp : IsPeelable P T) :
    Bipartite.fourCycleCount (edgeMatrix P) ≤ (T : ℝ) * P.card := by
  have h := peelable_cycle_representations_bound P T hp
  have hr : ((Bipartite.cycleRepresentations (edgeMatrix P)).card : ℝ) ≤
      4 * (T : ℝ) * P.card := by exact_mod_cast h
  rw [← Bipartite.fourCycleCount_eq_card] at hr
  linarith

theorem peelable_fourCycleCount_real_bound {n : ℕ}
    (P : Finset (Fin n × Fin n)) (T : ℕ) (hp : IsPeelable P T)
    (threshold : ℝ) (hthreshold : ((T - 1 : ℕ) : ℝ) ≤ threshold) :
    Bipartite.fourCycleCount (edgeMatrix P) ≤ threshold * P.card := by
  have h := peelable_cycle_representations_pred_bound P T hp
  have hr : ((Bipartite.cycleRepresentations (edgeMatrix P)).card : ℝ) ≤
      4 * ((T - 1 : ℕ) : ℝ) * P.card := by exact_mod_cast h
  rw [← Bipartite.fourCycleCount_eq_card] at hr
  have hm := mul_le_mul_of_nonneg_right hthreshold (Nat.cast_nonneg P.card : (0 : ℝ) ≤ P.card)
  nlinarith

theorem peel_fourCycleCount_bound {n : ℕ} (P : Finset (Fin n × Fin n))
    (threshold : ℝ) (ht : 0 ≤ threshold) :
    Bipartite.fourCycleCount (edgeMatrix (peel P ⌈threshold⌉₊).2) ≤
      threshold * (peel P ⌈threshold⌉₊).2.card := by
  apply peelable_fourCycleCount_real_bound _ _ (peel_peelable P _) threshold
  by_cases hzero : ⌈threshold⌉₊ = 0
  · simpa [hzero] using ht
  · exact (Nat.lt_ceil.mp (by omega : ⌈threshold⌉₊ - 1 < ⌈threshold⌉₊)).le

end GeneralizedSorting
