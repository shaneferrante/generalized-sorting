import OptimalSorting.Search
import Mathlib.Data.Finset.Sort

namespace OptimalSorting.Search

/-- Take the smallest identifiers in a group of rows tied on first-touch time. -/
def takeIds (k : ℕ) (U : Finset ℕ) := ((U.sort (· ≤ ·)).take k).toFinset

theorem takeIds_subset (k : ℕ) (U : Finset ℕ) : takeIds k U ⊆ U := by
  intro u hu
  exact (Finset.mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hu))

theorem takeIds_card (k : ℕ) (U : Finset ℕ) :
    (takeIds k U).card = min k U.card := by
  unfold takeIds
  rw [List.toFinset_card_of_nodup ((Finset.sort_nodup ..).take)]
  simp

/-- Select the latest-touch rows; those touched now fill only slots left by later rows. -/
def quota (g : Search) (U : Finset ℕ) : List ℕ → Finset ℕ
  | [] => takeIds g.quotaSize U
  | y :: ys =>
    let late := g.quota (U \ g.good y) ys
    late ∪ takeIds (g.quotaSize - late.card) (U ∩ g.good y)

theorem quota_spec (g : Search) (ys : List ℕ) (U : Finset ℕ) :
    g.quota U ys ⊆ U ∧ (g.quota U ys).card = min g.quotaSize U.card := by
  induction ys generalizing U with
  | nil => exact ⟨takeIds_subset .., takeIds_card ..⟩
  | cons y ys ih =>
    let V := U \ g.good y
    let D := U ∩ g.good y
    obtain ⟨hsub, hc⟩ := ih V
    let early := takeIds (g.quotaSize - (g.quota V ys).card) D
    have he : early ⊆ D := takeIds_subset .. 
    have hd : Disjoint (g.quota V ys) early := by
      refine Finset.disjoint_left.mpr fun a ha hb => ?_
      exact (Finset.mem_sdiff.mp (hsub ha)).2 (Finset.mem_inter.mp (he hb)).2
    change g.quota V ys ∪ early ⊆ U ∧ _
    refine ⟨Finset.union_subset (hsub.trans Finset.sdiff_subset)
      (he.trans Finset.inter_subset_left), ?_⟩
    change (g.quota V ys ∪ early).card = _
    rw [Finset.card_union_of_disjoint hd, takeIds_card, hc]
    have htotal : V.card + D.card = U.card := Finset.card_sdiff_add_card_inter _ _
    omega

theorem quota_all (g : Search) (ys : List ℕ) (U : Finset ℕ) (h : U.card ≤ g.quotaSize) :
    g.quota U ys = U := by
  obtain ⟨hs, hc⟩ := g.quota_spec ys U
  exact Finset.eq_of_subset_of_card_le hs (by omega)

/-- An unselected witness survives until its column fits inside the quota. -/
theorem quota_contains (g : Search) (I A : Finset ℕ) (ys : List ℕ) (i : ℕ) (hi : i ∈ I)
    (hw : g.Walk I A ys) (hx : g.col i ∉ A ∪ ys.toFinset)
    (hu : g.row i ∈ g.untouched A (g.col i))
    (hend : ¬g.Active (A ∪ ys.toFinset) (g.col i)) :
    g.row i ∈ g.quota (g.untouched A (g.col i)) ys := by
  induction ys generalizing A with
  | nil =>
    simp only [List.toFinset_nil, Finset.union_empty] at hx hend
    have hsmall : (g.untouched A (g.col i)).card ≤ g.quotaSize := by
      by_contra! hl; exact hend ⟨hx, hl⟩
    rwa [g.quota_all _ _ hsmall]
  | cons y ys ih =>
    by_cases hsmall : (g.untouched A (g.col i)).card ≤ g.quotaSize
    · rwa [g.quota_all _ _ hsmall]
    · have hA : g.col i ∉ A := fun h => hx (Finset.mem_union_left _ h)
      have hn : g.row i ∉ g.good y := fun hh =>
        hw.2.1 i hi ⟨hh, hA, Nat.lt_of_not_ge hsmall⟩
      have he : insert y A ∪ ys.toFinset = A ∪ (y :: ys).toFinset := by simp
      have hnext := ih (insert y A) hw.2.2 (he ▸ hx)
        (by rw [g.untouched_insert]; exact Finset.mem_sdiff.mpr ⟨hu, hn⟩) (he ▸ hend)
      rw [g.untouched_insert] at hnext
      exact Finset.mem_union_left _ hnext

def Covered (g : Search) (S : Finset ℕ) (order : List ℕ) (u x : ℕ) : Prop :=
  x ∈ S ∨ u ∈ g.quota (g.neighbors x) order

instance (g : Search) (S : Finset ℕ) (order : List ℕ) (u x : ℕ) :
    Decidable (g.Covered S order u x) := inferInstanceAs (Decidable (_ ∨ _))

theorem every_witness_covered (g : Search) (I : Finset ℕ) (ys : List ℕ)
    (ht : g.Topological I ∅ ys) (hc : I.image g.col = ys.toFinset)
    (hreal : ∀ i ∈ I, g.row i ∈ g.neighbors (g.col i)) :
    let S := (g.raw ∅ ys).toFinset
    ∀ i ∈ I, g.Covered S (g.canonical S I) (g.row i) (g.col i) := by
  intro S i hi
  obtain ⟨hw, hend⟩ := g.raw_spec I ys ∅ ∅ ht (by simp)
  obtain ⟨hcw, heq⟩ := g.canonical_spec I _ hw
  change (g.canonical S I).toFinset = S at heq
  by_cases hx : g.col i ∈ S
  · exact Or.inl hx
  · apply Or.inr
    have hcol : g.col i ∈ ys.toFinset := hc ▸ Finset.mem_image_of_mem g.col hi
    have hf : ¬ g.Active S (g.col i) := by
      simpa [S] using hend _ (Finset.mem_union_right _ hcol)
    have h := g.quota_contains I ∅ (g.canonical S I) i hi hcw
      (by simpa [heq] using hx) (by simpa [untouched] using hreal i hi)
      (by simpa [heq] using hf)
    simpa [untouched] using h

end OptimalSorting.Search
