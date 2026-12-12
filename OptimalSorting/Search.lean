import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

/-! Section 3 of the expected-query draft. Row and column identifiers need not be contiguous.
Occurrence identifiers keep repeated draws distinct. All states are finite. -/
namespace OptimalSorting

structure Search where
  neighbors : ℕ → Finset ℕ
  good : ℕ → Finset ℕ
  row : ℕ → ℕ
  col : ℕ → ℕ
  quotaSize : ℕ

namespace Search

variable (g : Search)

def untouched (A : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (g.neighbors x).filter fun u => ∀ y ∈ A, u ∉ g.good y

theorem untouched_anti {A B : Finset ℕ} (h : A ⊆ B) (x : ℕ) :
    g.untouched B x ⊆ g.untouched A x := by
  intro u hu
  obtain ⟨hu, ht⟩ := Finset.mem_filter.mp hu
  apply Finset.mem_filter.mpr
  exact ⟨hu, fun y hy => ht y (h hy)⟩

theorem untouched_insert (A : Finset ℕ) (x y : ℕ) :
    g.untouched (insert y A) x = g.untouched A x \ g.good y := by
  ext u
  simp [untouched, and_left_comm, and_comm]

def Active (A : Finset ℕ) (x : ℕ) : Prop :=
  x ∉ A ∧ g.quotaSize < (g.untouched A x).card

instance (A : Finset ℕ) (x : ℕ) : Decidable (g.Active A x) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem active_anti {A B : Finset ℕ} (h : A ⊆ B) {x : ℕ} (hb : g.Active B x) :
    g.Active A x :=
  ⟨fun ha => hb.1 (h ha), hb.2.trans_le (Finset.card_le_card (g.untouched_anti h x))⟩

def Blocks (A : Finset ℕ) (y i : ℕ) : Prop :=
  g.row i ∈ g.good y ∧ g.Active A (g.col i)

instance (A : Finset ℕ) (y i : ℕ) : Decidable (g.Blocks A y i) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem blocks_anti {A B : Finset ℕ} (h : A ⊆ B) {y i : ℕ} (hb : g.Blocks B y i) :
    g.Blocks A y i := ⟨hb.1, g.active_anti h hb.2⟩

def Feasible (I A : Finset ℕ) (y : ℕ) : Prop := ∀ i ∈ I, ¬ g.Blocks A y i

instance (I A : Finset ℕ) (y : ℕ) : Decidable (g.Feasible I A y) :=
  inferInstanceAs (Decidable (∀ i ∈ I, _))

theorem feasible_mono {I A B : Finset ℕ} (h : A ⊆ B) {y : ℕ} (hf : g.Feasible I A y) :
    g.Feasible I B y := fun i hi hb => hf i hi (g.blocks_anti h hb)

/-- Raw traversal, given an order of the candidates. -/
def raw (g : Search) (A : Finset ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys =>
    if g.Active A y then y :: g.raw (insert y A) ys else g.raw A ys

/-- The predecessors of a visited candidate have already been processed.
This property uses just the witness-row cross comparisons. -/
def Topological (g : Search) (I : Finset ℕ) (seen : Finset ℕ) : List ℕ → Prop
  | [] => True
  | y :: ys => (∀ i ∈ I, g.row i ∈ g.good y → g.col i ∈ seen) ∧
               g.Topological I (insert y seen) ys

def Walk (g : Search) (I A : Finset ℕ) : List ℕ → Prop
  | [] => True
  | y :: ys => y ∉ A ∧ g.Feasible I A y ∧ g.Walk I (insert y A) ys

theorem raw_spec (I : Finset ℕ) (ys : List ℕ) (A seen : Finset ℕ)
    (ht : g.Topological I seen ys) (hs : ∀ x ∈ seen, ¬g.Active A x) :
    g.Walk I A (g.raw A ys) ∧
    ∀ x ∈ seen ∪ ys.toFinset, ¬g.Active (A ∪ (g.raw A ys).toFinset) x := by
  induction ys generalizing A seen with
  | nil => simpa [raw, Walk] using hs
  | cons y ys ih =>
    obtain ⟨hp, ht⟩ := ht
    have hf : g.Feasible I A y :=
      fun i hi hb => hs _ (hp i hi hb.1) hb.2
    by_cases ha : g.Active A y
    · have hs' : ∀ x ∈ insert y seen, ¬g.Active (insert y A) x := by
        intro x hx hb
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hb.1 (Finset.mem_insert_self ..)
        · exact hs _ hx (g.active_anti (Finset.subset_insert ..) hb)
      obtain ⟨hw, hend⟩ := ih (insert y A) (insert y seen) ht hs'
      simp only [raw, if_pos ha, List.toFinset_cons, Walk]
      refine ⟨⟨ha.1, hf, hw⟩, ?_⟩
      simpa [Finset.union_insert, Finset.insert_union] using hend
    · have hs' : ∀ x ∈ insert y seen, ¬g.Active A x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ha
        · exact hs _ hx
      obtain ⟨hw, hend⟩ := ih A (insert y seen) ht hs'
      simp only [raw, if_neg ha, List.toFinset_cons]
      exact ⟨hw, by simpa [Finset.union_insert, Finset.insert_union] using hend⟩

theorem raw_subset (A : Finset ℕ) (ys : List ℕ) : (g.raw A ys).toFinset ⊆ ys.toFinset := by
  induction ys generalizing A with
  | nil => simp [raw]
  | cons y ys ih =>
    simp only [raw, List.toFinset_cons]
    split
    · rw [List.toFinset_cons]
      exact Finset.insert_subset_insert _ (ih _)
    · exact (ih _).trans (Finset.subset_insert ..)

/-- A prefix of the replay can always be extended using the first missing raw selection. -/
theorem walk_available (I B A : Finset ℕ) (ys : List ℕ) (hw : g.Walk I B ys)
    (hBA : B ⊆ A) (hm : ¬ys.toFinset ⊆ A) :
    ∃ y ∈ ys.toFinset, y ∉ A ∧ g.Feasible I A y := by
  induction ys generalizing B with
  | nil => simp at hm
  | cons y ys ih =>
    rw [List.toFinset_cons] at hm ⊢
    by_cases hy : y ∈ A
    · have hm' : ¬ys.toFinset ⊆ A := fun h => hm (Finset.insert_subset hy h)
      obtain ⟨z, hz, hza, hf⟩ := ih (insert y B) hw.2.2 (Finset.insert_subset hy hBA) hm'
      exact ⟨z, Finset.mem_insert_of_mem hz, hza, hf⟩
    · exact ⟨y, Finset.mem_insert_self .., hy, g.feasible_mono hBA hw.2.1⟩

def choices (S I A : Finset ℕ) : Finset ℕ :=
  (S \ A).filter (g.Feasible I A)

/-- Canonical least-identifier replay on a fixed selected set. -/
def replay (g : Search) (S I A : Finset ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let C := g.choices S I A
    if h : C.Nonempty then
      let y := C.min' h
      y :: g.replay S I (insert y A) k
    else []

theorem replay_spec {S I : Finset ℕ}
    (avail : ∀ A, ¬S ⊆ A → (g.choices S I A).Nonempty)
    (k : ℕ) (A : Finset ℕ) (hk : (S \ A).card ≤ k) :
    g.Walk I A (g.replay S I A k) ∧ (g.replay S I A k).toFinset = S \ A := by
  induction k generalizing A with
  | zero =>
    have he := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    simp [replay, Walk, he]
  | succ k ih =>
    simp only [replay]
    split
    next h =>
      let y := (g.choices S I A).min' h
      have hy : y ∈ g.choices S I A := Finset.min'_mem _ _
      obtain ⟨⟨hys, hya⟩, hf⟩ := Finset.mem_filter.mp hy |>.imp_left Finset.mem_sdiff.mp
      have he : S \ insert y A = (S \ A).erase y := by ext; simp; tauto
      have hym : y ∈ S \ A := Finset.mem_sdiff.mpr ⟨hys, hya⟩
      have hk' : (S \ insert y A).card ≤ k := by
        rw [he, Finset.card_erase_of_mem hym]; omega
      obtain ⟨hw, hs⟩ := ih _ hk'
      refine ⟨⟨hya, hf, hw⟩, ?_⟩
      rw [List.toFinset_cons]
      change insert y (g.replay S I (insert y A) k).toFinset = _
      rw [hs, he, Finset.insert_erase hym]
    next h =>
      have hsub : S ⊆ A := by by_contra hh; exact h (avail A hh)
      simp [Walk, Finset.sdiff_eq_empty_iff_subset.mpr hsub]

def canonical (S I : Finset ℕ) := g.replay S I ∅ S.card

theorem canonical_spec (I : Finset ℕ) (rawOrder : List ℕ) (hw : g.Walk I ∅ rawOrder) :
    let S := rawOrder.toFinset
    g.Walk I ∅ (g.canonical S I) ∧ (g.canonical S I).toFinset = S := by
  let S := rawOrder.toFinset
  have avail : ∀ A, ¬S ⊆ A → (g.choices S I A).Nonempty := by
    intro A ha
    obtain ⟨y, hy, hya, hf⟩ := g.walk_available I ∅ A rawOrder hw (Finset.empty_subset _) ha
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, hya⟩, hf⟩⟩
  simpa [canonical] using g.replay_spec avail S.card ∅ (by simp)

end Search
end OptimalSorting
