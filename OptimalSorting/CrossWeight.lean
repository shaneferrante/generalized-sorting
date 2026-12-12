import OptimalSorting.ScreenedPair

namespace OptimalSorting.Incidences.Array
open Finset Model SampleCount CrossCost
variable {n : ℕ} {G : Graph n} (a : Array G)

def crossWeight (R W : Finset ℕ) (rev : Bool) := ∑ j ∈ R,
  badDegree W (a.code rev) (a.code rev j) * badDegree W (a.code (!rev)) (a.code (!rev) j)

theorem crossWeight_transpose (R W : Finset ℕ) (rev : Bool) :
    a.crossWeight R W (!rev) = a.crossWeight R W rev := by
  unfold crossWeight; simp only [Bool.not_not,mul_comm (badDegree W (a.code (!rev)) _)]

theorem crossWeight_mono {U R V W : Finset ℕ} (hu : U ⊆ R) (hv : V ⊆ W) (rev : Bool) :
    a.crossWeight U V rev ≤ a.crossWeight R W rev := by
  unfold crossWeight
  apply (sum_le_sum_of_subset hu).trans
  exact sum_le_sum (fun j _ => Nat.mul_le_mul (badDegree_mono hv _ _) (badDegree_mono hv _ _))

theorem crossWeight_plain {R W : Finset ℕ} (hr : R ⊆ a.allSlots) (hs : W ⊆ R) (rev : Bool) (hw : 0 < a.width) :
    a.crossWeight R W rev ≤ W.card*a.width^2 := by
  have hc (y) : badDegree W (a.code (!rev)) y ≤ a.width :=
    DegreeSplit.degree_le a.allSlots W (hs.trans hr) (a.vertex (!rev)) hw y
  calc
    _ ≤ ∑ j ∈ R, badDegree W (a.code rev) (a.code rev j)*a.width :=
      sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (hc _))
    _ = (∑ j ∈ R, badDegree W (a.code rev) (a.code rev j))*a.width := (sum_mul ..).symm
    _ ≤ (a.width*W.card)*a.width := Nat.mul_le_mul_right _ (a.sum_bad_degree W R hr hs rev hw)
    _ = _ := by ring

/-- Rewrite the sum over physical slots as a sum over distinct adjacent pairs.
No parallel incidences are introduced by the degree split. -/
theorem crossWeight_rows (R W : Finset ℕ) (hr : R ⊆ a.allSlots) :
    a.crossWeight R W false = ∑ u ∈ a.columns R true, ∑ y ∈ a.neighbors R true u,
      badDegree W (a.code false) u * badDegree W (a.code true) y := by
  let A := badDegree W (a.code false)
  let B := badDegree W (a.code true)
  let row := a.code false
  let col := a.code true
  let C := a.columns R true
  have hm (j : ℕ) (hj : j ∈ R) : row j ∈ C := mem_image_of_mem _ hj
  change ∑ j ∈ R, A (row j)*B (col j) = _
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro u _
  let F := R.filter (row · = u)
  have hinj : Set.InjOn col F := by
    intro j hj l hl hc
    obtain ⟨hj,hu⟩ := mem_filter.mp hj
    obtain ⟨hl,hv⟩ := mem_filter.mp hl
    exact a.cell_inj (hr hj) (hr hl) false (hu.trans hv.symm) hc
  change (∑ j ∈ F, A (row j)*B (col j)) = ∑ y ∈ F.image col, A u*B y
  rw [sum_image (fun j hj l hl he => hinj hj hl he)]
  exact sum_congr rfl (fun j hj => by rw [(mem_filter.mp hj).2])

theorem crossWeight_sparse {R W : Finset ℕ} (hr : R ⊆ a.allSlots) (hs : W ⊆ R)
    (s : ℕ) (hw : 0 < a.width) (hover : ¬a.overlapFault R W s) :
    8*a.crossWeight R W false ≤ 5*W.card*s*a.width := by
  rw [a.crossWeight_rows R W hr]
  apply overlap_cross_weight (a.columns R true) (a.neighbors R true) (a.highColumns R W s)
  · exact fun u _ => a.degree R hr true u hw
  · exact fun u hu => le_of_not_gt (fun hh => hover ⟨u,hu,hh⟩)
  · exact fun _ _ y _ => DegreeSplit.degree_le a.allSlots W (hs.trans hr) (a.vertex true) hw y
  · intro u _ y hy hlow
    have hyC : y ∈ a.columns R false := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact mem_image_of_mem _ (mem_filter.mp hj).1
    exact le_of_lt (lt_of_not_ge (fun hh => hlow (mem_filter.mpr ⟨hyC,hh⟩)))
  · exact (card_eq_sum_card_fiberwise (f := a.code false) (fun j hj => mem_image_of_mem _ (hs hj))).ge

theorem crossBound_le {R W : Finset ℕ} (rev : Bool) (P : Finset ℕ) (N M T : ℕ) (hN : 0 < N)
    (hm : W.card ≤ M) (ht : a.crossWeight R W rev ≤ T) :
    a.crossBound R P W rev N ≤ N*(M/(P.card:ℝ)) + (N:ℝ)^2/(P.card:ℝ)^2*T := by
  have hh : (∑ j ∈ R, (badDegree W (a.code rev) (a.code rev j):ℝ)*badDegree W (a.code (!rev)) (a.code (!rev) j)) =
      (a.crossWeight R W rev:ℝ) := by simp [crossWeight]
  unfold crossBound; rw [hh]
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  apply add_le_add
  · gcongr
  · apply mul_le_mul _ (by exact_mod_cast ht) (by positivity) (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith

end OptimalSorting.Incidences.Array
