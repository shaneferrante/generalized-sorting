import OptimalSorting.Pair

namespace OptimalSorting.Incidences.Array
open Finset SearchProgram Layout SampleCount Model

/-- Positive columns in the second pass are charged to errors at first-pass
negative endpoints. This is pathwise and therefore permits an adaptive remainder. -/
theorem two_pass_charge (W oldNeg V : Finset ℕ) (col : ℕ → ℕ) (neg : ℕ → Bool) (s : ℕ)
    (hpos : ∀ y ∈ W.image col, neg y = false → s ≤ 2*badDegree W col y)
    (hov : ∀ y ∈ W.image col, neg y = false → 8*badDegree W col y ≤ 8*badDegree oldNeg col y+s) :
    3*(W ∩ V).card ≤ 3*((W.filter (fun j => neg (col j))) ∩ V).card + 4*oldNeg.card := by
  let C := (W.image col).filter fun y => neg y = false
  let pos := W.filter fun j => neg (col j) = false
  let survive := (W.filter fun j => neg (col j)) ∩ V
  have hcharge := Screening.reverse_positive_charge C (badDegree W col) (badDegree oldNeg col) s
    (fun y hy => hpos y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
    (fun y hy => hov y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
  have hsize : pos.card = ∑ y ∈ C, badDegree W col y := by
    rw [card_eq_sum_card_fiberwise (s := pos) (t := C) (f := col) (fun j hj =>
      mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)]
    apply sum_congr rfl
    intro y hy
    have hn := (mem_filter.mp hy).2
    unfold badDegree; congr 1; ext j
    simp only [pos,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,h.2 ▸ hn⟩,h.2⟩
  have hold : ∑ y ∈ C, badDegree oldNeg col y ≤ oldNeg.card := by
    let T := C ∪ oldNeg.image col
    have ht := card_eq_sum_card_fiberwise (s := oldNeg) (t := T) (f := col)
      (fun j hj => mem_union_right _ (mem_image_of_mem _ hj))
    exact (sum_le_sum_of_subset_of_nonneg (s := C) (t := T) (f := badDegree oldNeg col) subset_union_left (fun _ _ _ => Nat.zero_le _)).trans_eq ht.symm
  have hsub : W ∩ V ⊆ survive ∪ pos := by
    intro j hj
    obtain ⟨hw,hv⟩ := mem_inter.mp hj
    cases hn : neg (col j)
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,hn⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨hw,hn⟩,hv⟩)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  change 3*(W ∩ V).card ≤ 3*survive.card+4*oldNeg.card
  omega

end OptimalSorting.Incidences.Array
