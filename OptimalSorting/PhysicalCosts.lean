import OptimalSorting.Incidences
import OptimalSorting.CrossCost

namespace OptimalSorting.Incidences.Array
open Finset Model SearchProgram Layout SampleCount CrossCost
variable {n : ℕ} {G : Graph n} (a : Array G)

/-- Count precisely the actual queried cross edges by their original incidence identifiers. -/
theorem cross_size (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool) (quota : ℕ)
    (rows cols : Finset ℕ) :
    (a.layout R hr rev quota).crossCost rows (sortRows cols) =
      (R.filter fun j => a.code rev j ∈ rows ∧ a.code (!rev) j ∈ cols).card := by
  let U := R.filter fun j => a.code rev j ∈ rows ∧ a.code (!rev) j ∈ cols
  have hsum := card_eq_sum_card_fiberwise (s := U) (t := cols) (f := a.code (!rev))
    (fun j hj => (mem_filter.mp hj).2.2)
  rw [hsum]
  have hterm (y : ℕ) (hy : y ∈ cols) :
      (rows ∩ a.neighbors R rev y).card = (U.filter (a.code (!rev) · = y)).card := by
    let F := U.filter (a.code (!rev) · = y)
    have he : F.image (a.code rev) = rows ∩ a.neighbors R rev y := by
      ext u
      simp only [F,U,neighbors,mem_image,mem_filter,mem_inter]
      constructor
      · rintro ⟨j,⟨⟨hj,h₁,_⟩,h₂⟩,rfl⟩
        exact ⟨h₁,j,⟨hj,h₂⟩,rfl⟩
      · rintro ⟨hu,j,⟨hj,h₂⟩,rfl⟩
        exact ⟨j,⟨⟨hj,hu,h₂ ▸ hy⟩,h₂⟩,rfl⟩
    rw [← he]
    apply card_image_of_injOn
    intro j hj k hk hrow
    obtain ⟨hj,hjcol⟩ := mem_filter.mp hj
    obtain ⟨hk,hkcol⟩ := mem_filter.mp hk
    exact a.cell_inj (hr (mem_filter.mp hj).1) (hr (mem_filter.mp hk).1) rev hrow (hjcol.trans hkcol.symm)
  unfold Layout.crossCost
  have ht : ((sortRows cols).map fun y => (rows ∩ (a.layout R hr rev quota).neighbors y).card).sum =
      ∑ y ∈ cols, (rows ∩ a.neighbors R rev y).card := by
    simpa [sortRows,layout] using (List.sum_toFinset (fun y => (rows ∩ a.neighbors R rev y).card)
      (Finset.sort_nodup (· ≤ ·) cols)).symm
  exact ht.trans (sum_congr rfl hterm)

def family (P E : Finset ℕ) (v : ℕ → ℕ) (z : ℕ) :=
  (univ : Finset P).filter fun t => t.val ∈ E ∧ v t.val = z

theorem hit_iff {P : Finset ℕ} (E : Finset ℕ) (v : ℕ → ℕ) (z : ℕ) {N : ℕ} (w : Tape N P) :
    0 < hits (family P E v z) w ↔ z ∈ (observed P w ∩ E).image v := by
  rw [hits,card_pos]
  change (∃ i, i ∈ univ.filter (fun i => w i ∈ family P E v z)) ↔ _
  simp only [mem_filter,mem_univ,true_and,family,mem_image,mem_inter,observed]
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨_,⟨⟨i,rfl⟩,hi⟩,he⟩
  · rintro ⟨j,⟨⟨i,rfl⟩,hj⟩,rfl⟩
    exact ⟨i,hj,rfl⟩

theorem expected_cross (R P E : Finset ℕ) (hr : R ⊆ a.allSlots) (hP : P.Nonempty)
    (rev : Bool) (quota N : ℕ) :
    let p := a.layout R hr rev quota
    let rb := fun j => family P E (a.code rev) (a.code rev j)
    let cb := fun j => family P E (a.code (!rev)) (a.code (!rev) j)
    average (fun w : Tape N P =>
      let I := observed P w ∩ E
      (p.crossCost (I.image p.row) (sortRows (I.image p.col)) : ℝ)) ≤
      ∑ j ∈ R, ((N:ℝ)*mass (rb j ∩ cb j) + (N:ℝ)*((N:ℝ)-1)*mass (rb j)*mass (cb j)) := by
  letI : Nonempty P := hP.to_subtype
  have hh := cross_query_bound R (fun j => family P E (a.code rev) (a.code rev j))
    (fun j => family P E (a.code (!rev)) (a.code (!rev) j)) N
  apply le_trans (b := average _) _ hh
  apply average_mono
  intro w
  dsimp only
  rw [a.cross_size]
  simp only [crossQueries,hit_iff,layout]; exact le_rfl


def badDegree (E : Finset ℕ) (v : ℕ → ℕ) (z : ℕ) := (E.filter (v · = z)).card

theorem family_size (P E : Finset ℕ) (hE : E ⊆ P) (v : ℕ → ℕ) (z : ℕ) :
    (family P E v z).card = badDegree E v z := by
  have he : (family P E v z).image Subtype.val = E.filter (v · = z) := by
    ext j
    simp only [family,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨t,ht,rfl⟩; exact ht
    · rintro ⟨hj,hv⟩; exact ⟨⟨j,hE hj⟩,⟨hj,hv⟩,rfl⟩
  rw [badDegree,← he,card_image_of_injective _ Subtype.val_injective]

theorem common_size (R P E : Finset ℕ) (hr : R ⊆ a.allSlots) (hER : E ⊆ R) (hEP : E ⊆ P)
    (rev : Bool) (j : ℕ) (hj : j ∈ R) :
    (family P E (a.code rev) (a.code rev j) ∩ family P E (a.code (!rev)) (a.code (!rev) j)).card =
      if j ∈ E then 1 else 0 := by
  let S := family P E (a.code rev) (a.code rev j) ∩ family P E (a.code (!rev)) (a.code (!rev) j)
  have hs (x : P) (hx : x ∈ S) : x.val = j ∧ j ∈ E := by
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    obtain ⟨hxE,hrow⟩ := (mem_filter.mp h₁).2
    have hcol := (mem_filter.mp h₂).2.2
    have he := a.cell_inj (hr (hER hxE)) (hr hj) rev hrow hcol
    exact ⟨he,he ▸ hxE⟩
  change S.card = _
  by_cases hjE : j ∈ E
  · have he : S = {⟨j,hEP hjE⟩} := by
      ext x
      constructor
      · exact fun hx => mem_singleton.mpr (Subtype.ext (hs x hx).1)
      · intro hx; rcases mem_singleton.mp hx with rfl; simp [S,family,hjE]
    simp [he,hjE]
  · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => hjE (hs x hx).2)
    simp [he,hjE]

/-- Equation (2) with the exact coefficients for N independent padded draws.
The diagonal counts every eligible mistake once, even when both endpoints are hit
by the same draw. -/
theorem physical_cross_bound (R P E : Finset ℕ) (hr : R ⊆ a.allSlots) (hP : P.Nonempty)
    (hER : E ⊆ R) (hEP : E ⊆ P) (rev : Bool) (quota N : ℕ) :
    let p := a.layout R hr rev quota
    average (fun w : Tape N P =>
      let I := observed P w ∩ E
      (p.crossCost (I.image p.row) (sortRows (I.image p.col)) : ℝ)) ≤
      N*(E.card/(P.card:ℝ)) + (N:ℝ)*((N:ℝ)-1)/(P.card:ℝ)^2 *
        ∑ j ∈ R, (badDegree E (a.code rev) (a.code rev j):ℝ) * badDegree E (a.code (!rev)) (a.code (!rev) j) := by
  apply (a.expected_cross R P E hr hP rev quota N).trans
  rw [mul_sum]
  have hdiag : ∑ j ∈ R, (if j ∈ E then (N:ℝ)/(P.card:ℝ) else 0) =
      N*(E.card/(P.card:ℝ)) := by
    rw [sum_ite_mem,inter_eq_right.mpr hER]
    simp; ring
  rw [← hdiag,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  dsimp only [mass]
  rw [a.common_size R P E hr hER hEP rev j hj,family_size _ _ hEP,family_size _ _ hEP,Fintype.card_coe]
  by_cases hjE : j ∈ E <;> simp only [hjE,if_true,if_false,Nat.cast_one,Nat.cast_zero] <;> apply le_of_eq <;> ring

end OptimalSorting.Incidences.Array
