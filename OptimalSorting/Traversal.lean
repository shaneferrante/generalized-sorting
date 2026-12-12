import OptimalSorting.Compression

namespace OptimalSorting.Search

def sources (g : Search) (I remaining : Finset ℕ) : Finset ℕ :=
  remaining.filter fun y => ∀ i ∈ I, g.row i ∈ g.good y → g.col i ∉ remaining

/-- Each observed arc goes from an earlier column to a later one. Ranks are used
only to prove the source set is inhabited; the public traversal uses cross answers. -/
theorem sources_nonempty (g : Search) (I R : Finset ℕ) (hn : R.Nonempty)
    (rank : ℕ → ℕ) (hr : ∀ i ∈ I, ∀ y, g.row i ∈ g.good y → rank (g.col i) < rank y) :
    (g.sources I R).Nonempty := by
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image R rank hn
  exact ⟨y, Finset.mem_filter.mpr ⟨hy, fun i hi hg hR =>
    (Nat.not_lt_of_ge (hmin _ hR)) (hr i hi y hg)⟩⟩

def topo (g : Search) (I R : Finset ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    if h : (g.sources I R).Nonempty then
      let y := (g.sources I R).min' h
      y :: g.topo I (R.erase y) k
    else []

theorem topo_spec (g : Search) (I : Finset ℕ) (rank : ℕ → ℕ)
    (hr : ∀ i ∈ I, ∀ y, g.row i ∈ g.good y → rank (g.col i) < rank y)
    (k : ℕ) (R seen : Finset ℕ) (hk : R.card ≤ k) (hU : I.image g.col ⊆ R ∪ seen) :
    g.Topological I seen (g.topo I R k) ∧ (g.topo I R k).toFinset = R := by
  induction k generalizing R seen with
  | zero =>
    have he := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    simp [topo, Topological, he]
  | succ k ih =>
    simp only [topo]
    split
    next h =>
      let y := (g.sources I R).min' h
      have hy : y ∈ g.sources I R := Finset.min'_mem _ _
      obtain ⟨hyR, hyS⟩ := Finset.mem_filter.mp hy
      have hU' : I.image g.col ⊆ R.erase y ∪ insert y seen := by
        intro x hx
        rcases Finset.mem_union.mp (hU hx) with hx | hx
        · by_cases he : x = y <;> simp [he, hx]
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hx)
      obtain ⟨ht, he⟩ := ih (R.erase y) (insert y seen)
        (by rw [Finset.card_erase_of_mem hyR]; omega) hU'
      refine ⟨⟨?_, ht⟩, ?_⟩
      · intro i hi hg
        exact (Finset.mem_union.mp (hU (Finset.mem_image_of_mem _ hi))).resolve_left (hyS i hi hg)
      · rw [List.toFinset_cons]
        change insert y (g.topo I (R.erase y) k).toFinset = R
        rw [he, Finset.insert_erase hyR]
    next h =>
      have he : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp
        (fun hn => h (g.sources_nonempty I R hn rank hr))
      simp [Topological, he]

def candidates (g : Search) (I : Finset ℕ) := I.image g.col

def selected (g : Search) (I : Finset ℕ) :=
  let C := g.candidates I
  (g.raw ∅ (g.topo I C C.card)).toFinset

def search (g : Search) (I : Finset ℕ) :=
  let S := g.selected I
  g.Covered S (g.canonical S I)

theorem search_compresses_and_covers (g : Search) (I : Finset ℕ)
    (leftRank rightRank : ℕ → ℕ)
    (hbad : ∀ i ∈ I, rightRank (g.col i) < leftRank (g.row i))
    (hgood : ∀ u y, u ∈ g.good y → leftRank u < rightRank y)
    (hreal : ∀ i ∈ I, g.row i ∈ g.neighbors (g.col i)) :
    (∀ i ∈ I, g.search I (g.row i) (g.col i)) ∧
    ∃ A B : Finset ℕ, A ∪ B ⊆ I ∧ (A ∪ B).card ≤ 2 * (g.selected I).card ∧
      ∀ u x, g.search I u x ↔ g.Covered (A.image g.col) (g.decode A B) u x := by
  let C := g.candidates I
  have hr := fun i (hi : i ∈ I) y (hg : g.row i ∈ g.good y) =>
    (hbad i hi).trans (hgood _ _ hg)
  obtain ⟨ht, hc⟩ := g.topo_spec I rightRank hr C.card C ∅ le_rfl (by simp [C, candidates])
  refine ⟨g.every_witness_covered I _ ht hc.symm hreal, ?_⟩
  have hsub : g.selected I ⊆ I.image g.col := by
    simpa only [hc] using g.raw_subset ∅ (g.topo I C C.card)
  obtain ⟨A, B, ha, hb, hk, he, hd⟩ := g.reconstruct _ _ hsub
  exact ⟨A, B, Finset.union_subset ha hb, hk, fun u x => by rw [hd, he]; rfl⟩

def availableRows (g : Search) (L A : Finset ℕ) :=
  L.filter fun u => ∀ y ∈ A, u ∉ g.good y

theorem raw_selection_cost (g : Search) (L : Finset ℕ) (t : ℕ) (hk : g.quotaSize = 2*t)
    (ys : List ℕ) (A : Finset ℕ)
    (hg : ∀ y ∈ ys, g.neighbors y ⊆ L ∧ (g.neighbors y \ g.good y).card ≤ t) :
    (g.raw A ys).length * (t+1) ≤ (g.availableRows L A).card := by
  induction ys generalizing A with
  | nil => simp [raw]
  | cons y ys ih =>
    obtain ⟨hne, hbad⟩ := hg y (by simp)
    have hrest := fun z (hz : z ∈ ys) => hg z (List.mem_cons_of_mem _ hz)
    simp only [raw]
    split
    next ha =>
      let U := g.untouched A y
      let V := g.availableRows L A
      have hU : U ⊆ V := by
        intro u hu
        obtain ⟨hn, ht⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨hne hn, ht⟩
      have hsmall : (U \ g.good y).card ≤ t := by
        apply le_trans (Finset.card_le_card _) hbad
        intro u hu
        obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hu
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).1, hn⟩
      have hbig : 2*t < U.card := hk ▸ ha.2
      have hsum := Finset.card_sdiff_add_card_inter U (g.good y)
      have hrem := Finset.card_sdiff_add_card_inter V (g.good y)
      have hcons : (U ∩ g.good y).card ≤ (V ∩ g.good y).card :=
        Finset.card_le_card (Finset.inter_subset_inter hU (Finset.Subset.refl _))
      have he : g.availableRows L (insert y A) = V \ g.good y := by
        ext; simp [V, availableRows, and_left_comm, and_comm]
      have hrec := ih (insert y A) hrest
      rw [he] at hrec
      change (_ + 1) * (t+1) ≤ V.card
      rw [Nat.add_mul, Nat.one_mul]; omega
    next => exact ih A hrest

end OptimalSorting.Search
