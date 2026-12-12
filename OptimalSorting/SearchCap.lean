import OptimalSorting.MaskedSearch
import Mathlib.Algebra.Order.Floor.Div

namespace OptimalSorting.Incidences.Array
open Finset Model SearchProgram Layout SampleCount

variable {n : ℕ} {G : Graph n} (a : Array G)

theorem good_at (h : Hidden G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (q : ℕ) {j : ℕ} (hj : j ∈ R) :
    let p := a.layout R hr rev q
    p.row j ∈ (p.truth h).good (p.col j) ↔ h.answer (a.edges[j]'(mem_range.mp (hr hj))) =
      a.predict (a.edges[j]'(mem_range.mp (hr hj))) := by
  have hn : a.code rev j ∈ a.neighbors R rev (a.code (!rev) j) :=
    mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩,rfl⟩
  simp [Layout.truth,Layout.view,layout,hn,a.physical_at R hr rev hj]

theorem column_bad_rows (h : Hidden G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (q y : ℕ) :
    let p := a.layout R hr rev q
    (p.neighbors y \ (p.truth h).good y).card = badDegree (a.allBad h R hr rev q) p.col y := by
  let p := a.layout R hr rev q
  let E := a.allBad h R hr rev q
  let F := E.filter (p.col · = y)
  have hjR (j : ℕ) (hj : j ∈ E) : j ∈ R := by
    obtain ⟨_,hrj,_,_⟩ := (a.eligible_at h R a.allSlots hr rev q (fun _ => true)).mp hj
    exact hrj
  have he : F.image p.row = p.neighbors y \ (p.truth h).good y := by
    ext u; constructor
    · intro hu; obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      have hjE : j ∈ E := (mem_filter.mp hj).1
      have hy : p.col j = y := (mem_filter.mp hj).2
      subst y
      obtain ⟨_,hrj,hm,_⟩ := (a.eligible_at h R a.allSlots hr rev q (fun _ => true)).mp hjE
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨j,mem_filter.mpr ⟨hrj,rfl⟩,rfl⟩,?_⟩
      exact fun hg => hm ((a.good_at h R hr rev q hrj).mp hg)
    · intro hu; obtain ⟨hn,hg⟩ := mem_sdiff.mp hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
      obtain ⟨hrj,hy⟩ := mem_filter.mp hj
      refine mem_image.mpr ⟨j,mem_filter.mpr ⟨?_,hy⟩,rfl⟩
      apply (a.eligible_at h R a.allSlots hr rev q (fun _ => true)).mpr
      refine ⟨hr hrj,hrj,?_,rfl⟩
      intro hm; apply hg
      rw [← hy]; exact (a.good_at h R hr rev q hrj).mpr hm
  change (p.neighbors y \ (p.truth h).good y).card = F.card
  rw [← he]
  apply card_image_of_injOn
  intro j hj k hk hrow
  obtain ⟨hj,hy⟩ := mem_filter.mp hj
  obtain ⟨hk,hz⟩ := mem_filter.mp hk
  exact a.cell_inj (hr (hjR j hj)) (hr (hjR k hk)) rev hrow (hy.trans hz.symm)

theorem safe_cap (h : Hidden G) (R P I : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (t : ℕ) (neg : ℕ → Bool) (hw : 0 < a.width) (hn : a.edges.length ≤ n*a.width)
    (hI : I ⊆ (a.layout R hr rev (2*t)).eligible h R P neg)
    (hok : ∀ y, neg y = true → badDegree (a.allBad h R hr rev (2*t)) (a.code (!rev)) y ≤ t) :
    let p := a.layout R hr rev (2*t)
    ((p.truth h).selected I).card ≤ (2*n) ⌈/⌉ (t+1) := by
  let p := a.layout R hr rev (2*t)
  let g := p.truth h
  let C := g.candidates I
  let ys := g.topo I C C.card
  let L := R.image p.row
  have hL : L.card ≤ 2*n := a.copies R hr rev hw hn
  have hcols : ys.toFinset ⊆ C := topo_subset g I C C.card
  have hbound (y : ℕ) (hy : y ∈ ys) : g.neighbors y ⊆ L ∧ (g.neighbors y \ g.good y).card ≤ t := by
    have hyC := hcols (List.mem_toFinset.mpr hy)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hyC
    obtain ⟨_,_,_,hneg⟩ := (a.eligible_at h R P hr rev (2*t) neg).mp (hI hj)
    constructor
    · exact image_subset_image (filter_subset ..)
    · exact (a.column_bad_rows h R hr rev (2*t) _).le.trans (hok _ hneg)
  have hraw := g.raw_selection_cost L t rfl ys ∅ hbound
  have hlen := List.toFinset_card_le (g.raw ∅ ys)
  have hav : (g.availableRows L ∅).card ≤ L.card := card_le_card (filter_subset ..)
  have hmul := (Nat.mul_le_mul_right (t+1) hlen).trans (hraw.trans (hav.trans hL))
  have hceil : 2*n ≤ (t+1)*((2*n) ⌈/⌉ (t+1)) := (ceilDiv_le_iff_le_mul (Nat.succ_pos t)).mp le_rfl
  rw [Nat.mul_comm (t+1)] at hceil
  exact Nat.le_of_mul_le_mul_right (hmul.trans hceil) (Nat.succ_pos t)

end OptimalSorting.Incidences.Array
