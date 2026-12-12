import OptimalSorting.Cover
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OptimalSorting.Search

def prefixes (A : Finset ℕ) : List ℕ → List (Finset ℕ)
  | [] => [A]
  | y :: ys => A :: prefixes (insert y A) ys

/-- One retained blocker per possible selection suffices along the entire replay. -/
theorem last_blocker (g : Search) (I : Finset ℕ) (y : ℕ) (ys : List ℕ) (A : Finset ℕ) :
    ∃ J : Finset ℕ, J ⊆ I ∧ J.card ≤ 1 ∧ (∀ j ∈ J, g.Blocks A y j) ∧
      ∀ B ∈ prefixes A ys, (∃ i ∈ I, g.Blocks B y i) → ∃ j ∈ J, g.Blocks B y j := by
  induction ys generalizing A with
  | nil =>
    by_cases h : ∃ i ∈ I, g.Blocks A y i
    · obtain ⟨i, hi, hb⟩ := h
      exact ⟨{i}, by simpa using hi, by simp, by simpa using hb, by simpa [prefixes] using
        (fun _ : ∃ i ∈ I, g.Blocks A y i => hb)⟩
    · refine ⟨∅, by simp, by simp, by simp, ?_⟩
      simpa [prefixes] using h
  | cons x ys ih =>
    obtain ⟨J, hsub, hc, hall, hrep⟩ := ih (insert x A)
    by_cases hj : J.Nonempty
    · obtain ⟨j, hj⟩ := hj
      have hb : ∀ k ∈ J, g.Blocks A y k :=
        fun k hk => g.blocks_anti (Finset.subset_insert ..) (hall k hk)
      refine ⟨J, hsub, hc, hb, ?_⟩
      intro B hB h
      rcases List.mem_cons.mp hB with rfl | hB
      · exact ⟨j, hj, hb j hj⟩
      · exact hrep B hB h
    · have he := Finset.not_nonempty_iff_eq_empty.mp hj
      subst J
      by_cases h : ∃ i ∈ I, g.Blocks A y i
      · obtain ⟨i, hi, hb⟩ := h
        refine ⟨{i}, by simpa using hi, by simp, by simpa using hb, ?_⟩
        intro B hB h
        rcases List.mem_cons.mp hB with rfl | hB
        · exact ⟨i, by simp, hb⟩
        · simpa using (hrep B hB h)
      · refine ⟨∅, by simp, by simp, by simp, ?_⟩
        intro B hB hh
        rcases List.mem_cons.mp hB with rfl | hB
        · exact (h hh).elim
        · exact hrep B hB hh

theorem replay_congr (g : Search) (S I J A : Finset ℕ) (k : ℕ)
    (h : ∀ B ∈ prefixes A (g.replay S I A k), g.choices S I B = g.choices S J B) :
    g.replay S I A k = g.replay S J A k := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    have head_mem (l : List ℕ) : A ∈ prefixes A l := by cases l <;> simp [prefixes]
    have hnow := h A (head_mem _)
    simp only [replay, ← hnow]
    split
    next hc =>
      let y := (g.choices S I A).min' hc
      congr 1
      apply ih
      intro B hB
      apply h
      simpa [replay, hc, prefixes, y] using Or.inr (a := B = A) hB
    next => rfl

/-- The decoder reads anchor endpoints, then replays on all retained constraints. -/
def decode (g : Search) (anchors blockers : Finset ℕ) : List ℕ :=
  g.canonical (anchors.image g.col) (anchors ∪ blockers)

/-- Section 3 reconstruction, with occurrence positions and overlapping roles.
The decoder is independent of the encoder and of the unretained observations. -/
theorem reconstruct (g : Search) (S I : Finset ℕ) (hc : S ⊆ I.image g.col) :
    ∃ anchors blockers : Finset ℕ, anchors ⊆ I ∧ blockers ⊆ I ∧
      (anchors ∪ blockers).card ≤ 2 * S.card ∧ anchors.image g.col = S ∧
      g.decode anchors blockers = g.canonical S I := by
  classical
  have ha : ∀ y ∈ S, ∃ i ∈ I, g.col i = y := fun y hy => Finset.mem_image.mp (hc hy)
  -- Extend arbitrary choices off S, where their values never enter the encoding.
  let anchor (y : ℕ) := if h : ∃ i ∈ I, g.col i = y then h.choose else 0
  have ha' (y) (hy : y ∈ S) : anchor y ∈ I ∧ g.col (anchor y) = y := by
    simp only [anchor, dif_pos (ha y hy)]
    exact (ha y hy).choose_spec
  let H := S.image anchor
  have hH : H ⊆ I := by
    intro i hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
    exact (ha' y hy).1
  have hHS : H.image g.col = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
      rwa [(ha' z hz).2]
    · intro hy
      exact Finset.mem_image.mpr ⟨anchor y, Finset.mem_image_of_mem _ hy, (ha' y hy).2⟩
  let ys := g.canonical S I
  choose reps hsub hsize _hall hrep using fun y => g.last_blocker I y ys ∅
  let J := S.biUnion reps
  have hJ : J ⊆ I := by
    intro i hi
    obtain ⟨y, _, hiy⟩ := Finset.mem_biUnion.mp hi
    exact hsub y hiy
  have hjCard : J.card ≤ S.card := calc
    J.card ≤ ∑ y ∈ S, (reps y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ S, 1 := Finset.sum_le_sum fun y _ => hsize y
    _ = S.card := by simp
  refine ⟨H, J, hH, hJ, ?_, hHS, ?_⟩
  · have hhc : H.card ≤ S.card := Finset.card_image_le
    have := Finset.card_union_le H J
    omega
  unfold decode
  rw [hHS]
  symm
  apply g.replay_congr
  intro B hB
  ext y
  simp only [choices, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hy, hf⟩
    exact ⟨hy, fun i hi => hf i ((Finset.union_subset hH hJ) hi)⟩
  · rintro ⟨hy, hf⟩
    refine ⟨hy, fun i hi hb => ?_⟩
    obtain ⟨j, hj, hjb⟩ := hrep y B hB ⟨i, hi, hb⟩
    exact hf j (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy.1, hj⟩)) hjb

end OptimalSorting.Search
