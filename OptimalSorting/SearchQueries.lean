import OptimalSorting.SearchProgram

namespace OptimalSorting.SearchProgram.Layout
open Finset Model

variable {n : ℕ} {G : Graph n} (p : Layout G)

/-- The remaining good probes are charged to fresh rows, and the remaining bad probes
to edges of unselected candidate stars. This potential is restarted once on replay. -/
def potential (g : Search) (L C A T : Finset ℕ) :=
  (L \ T).card + ∑ y ∈ C \ A, (g.neighbors y \ g.good y).card

theorem potential_step (h : Hidden G) (L C A T : Finset ℕ) (y : ℕ)
    (hy : y ∈ C \ A) (hn : p.neighbors y ⊆ L) :
    let U := p.neighbors y \ T
    let B := U ∩ (p.truth h).good y
    U.card + potential (p.truth h) L C (insert y A) (T ∪ B) ≤ potential (p.truth h) L C A T := by
  let U := p.neighbors y \ T
  let B := U ∩ (p.truth h).good y
  let g := p.truth h
  have hB : B ⊆ L \ T := by
    intro u hu
    obtain ⟨hu,_⟩ := mem_inter.mp hu
    exact mem_sdiff.mpr ⟨hn (mem_sdiff.mp hu).1,(mem_sdiff.mp hu).2⟩
  have he : L \ (T ∪ B) = (L \ T) \ B := by ext; simp; tauto
  have hrow := card_sdiff_add_card_eq_card hB
  have hcol := sum_erase_add (C \ A) (fun z => (g.neighbors z \ g.good z).card) hy
  have hnew : (U \ g.good y).card ≤ (g.neighbors y \ g.good y).card := by
    apply card_le_card
    intro u hu
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hu).1).1,(mem_sdiff.mp hu).2⟩
  have hdraw := card_sdiff_add_card_inter U (g.good y)
  change U.card + ((L \ (T ∪ B)).card + ∑ z ∈ C \ insert y A, (g.neighbors z \ g.good z).card) ≤ _
  rw [he,sdiff_insert]
  change (U \ g.good y).card + B.card = U.card at hdraw
  change _ ≤ (L \ T).card + ∑ z ∈ C \ A, (g.neighbors z \ g.good z).card
  dsimp only at hcol
  omega

theorem raw_queries {α : Type} (h : Hidden G) (tape : ℕ → Bool) (i cap b : ℕ)
    (L C : Finset ℕ) (hn : ∀ y ∈ C, p.neighbors y ⊆ L)
    (failure : Program G α) (hf : (run h tape failure i).queries ≤ b)
    (finish : Finset ℕ → Program G α) (hend : ∀ S ⊆ C, (run h tape (finish S) i).queries ≤ b)
    (ys : List ℕ) (A T : Finset ℕ) (ha : A ⊆ C) (hys : ys.toFinset ⊆ C) :
    (run h tape (p.raw cap failure finish ys A T) i).queries ≤ b+potential (p.truth h) L C A T := by
  induction ys generalizing A T with
  | nil => exact (hend A ha).trans (Nat.le_add_right ..)
  | cons y ys ih =>
    rw [List.toFinset_cons,insert_subset_iff] at hys
    obtain ⟨hy,hr⟩ := hys
    simp only [raw]
    split
    next hact =>
      split
      next =>
        rw [p.learn_run _ _ _ _ _ sdiff_subset]
        have hrec := ih (insert y A) (T ∪ ((p.neighbors y \ T) ∩ (p.truth h).good y)) (insert_subset hy ha) hr
        have hstep := p.potential_step h L C A T y (mem_sdiff.mpr ⟨hy,hact.1⟩) (hn y hy)
        dsimp only at hstep ⊢
        omega
      next => exact hf.trans (Nat.le_add_right ..)
    next => exact ih A T ha hr

theorem replay_queries {α : Type} (h : Hidden G) (tape : ℕ → Bool) (i b : ℕ)
    (L C : Finset ℕ) (hn : ∀ y ∈ C, p.neighbors y ⊆ L)
    (known : ℕ → Finset ℕ) (I S : Finset ℕ) (hs : S ⊆ C) (k : ℕ) (A T : Finset ℕ)
    (finish : List (Finset ℕ) → Program G α) (hend : ∀ groups, (run h tape (finish groups) i).queries ≤ b) :
    (run h tape (p.replay known I S k A T finish) i).queries ≤ b+potential (p.truth h) L C A T := by
  induction k generalizing A T finish with
  | zero => exact (hend []).trans (Nat.le_add_right ..)
  | succ k ih =>
    simp only [replay]
    split
    next hc =>
      let y := (p.choices known I S A T).min' hc
      have hy : y ∈ S \ A := (filter_subset ..) (min'_mem _ hc)
      have hy' : y ∈ C \ A := mem_sdiff.mpr ⟨hs (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩
      rw [p.learn_run _ _ _ _ _ sdiff_subset]
      let U := p.neighbors y \ T
      let B := U ∩ (p.truth h).good y
      have hrec := ih (insert y A) (T ∪ B) (fun tail => finish (B::tail)) (fun tail => hend _)
      have hstep := p.potential_step h L C A T y hy' (hn y (mem_sdiff.mp hy').1)
      change U.card+potential (p.truth h) L C (insert y A) (T ∪ B) ≤ _ at hstep
      change (run h tape (p.replay known I S k (insert y A) (T ∪ B) (fun tail => finish (B::tail))) i).queries+U.card ≤ _
      omega
    next => exact (hend []).trans (Nat.le_add_right ..)

/-- Actual legal queries for one complete search, including paths that hit the cap.
Counting a bad edge once per traversal is sufficient for the bound in Section 4. -/
theorem search_queries (h : Hidden G) (tape : ℕ → Bool) (i cap : ℕ) (I L : Finset ℕ)
    (hn : ∀ y ∈ I.image p.col, p.neighbors y ⊆ L) :
    let C := I.image p.col
    (run h tape (p.search I cap) i).queries ≤ p.crossCost (I.image p.row) (sortRows C) +
      2*(L.card + ∑ y ∈ C, (p.neighbors y \ (p.truth h).good y).card) := by
  let C := I.image p.col
  let budget := potential (p.truth h) L C ∅ ∅
  have hrec (known : ℕ → Finset ℕ) (S : Finset ℕ) (hs : S ⊆ C) :
      (run h tape (p.replay known I S S.card ∅ ∅ fun labels =>
        .done (some (Report.mk S labels))) i).queries ≤ budget := by
    simpa only [Nat.zero_add] using p.replay_queries h tape i 0 L C hn known I S hs S.card ∅ ∅
      (fun labels => .done (some (Report.mk S labels))) (fun _ => le_rfl)
  have hraw (known : ℕ → Finset ℕ) :=
    p.raw_queries h tape i cap budget L C hn (.done none) (Nat.zero_le _)
      (fun S => p.replay known I S S.card ∅ ∅ (fun labels => .done (some (Report.mk S labels))))
      (hrec known) ((p.view known).topo I C C.card) ∅ ∅ (empty_subset C) (topo_subset ..)
  unfold search
  rw [p.cross_run]
  have hh := hraw (fun y => if y ∈ sortRows C then I.image p.row ∩ (p.truth h).good y else ∅)
  have hb : budget = L.card + ∑ y ∈ C, (p.neighbors y \ (p.truth h).good y).card := by
    simp [budget,potential,truth,view]
  change _ + p.crossCost _ (sortRows C) ≤ p.crossCost _ (sortRows C) + 2*_
  rw [← hb, two_mul, Nat.add_comm (p.crossCost _ _)]
  exact Nat.add_le_add_right hh _


theorem replay_degree_queries {α : Type} (h : Hidden G) (tape : ℕ → Bool) (i b D : ℕ)
    (known : ℕ → Finset ℕ) (I S : Finset ℕ) (hd : ∀ y ∈ S, (p.neighbors y).card ≤ D)
    (k : ℕ) (A T : Finset ℕ) (finish : List (Finset ℕ) → Program G α)
    (hend : ∀ groups, (run h tape (finish groups) i).queries ≤ b) :
    (run h tape (p.replay known I S k A T finish) i).queries ≤ b+k*D := by
  induction k generalizing A T finish with
  | zero => simpa only [replay,Nat.zero_mul,Nat.add_zero] using hend []
  | succ k ih =>
    simp only [replay]
    split
    next hc =>
      let y := (p.choices known I S A T).min' hc
      have hy : y ∈ S \ A := (filter_subset ..) (min'_mem _ hc)
      have hU : (p.neighbors y \ T).card ≤ D :=
        (card_le_card sdiff_subset).trans (hd y (mem_sdiff.mp hy).1)
      rw [p.learn_run _ _ _ _ _ sdiff_subset]
      let B := (p.neighbors y \ T) ∩ (p.truth h).good y
      have hrec := ih (insert y A) (T ∪ B) (fun tail => finish (B::tail)) (fun tail => hend _)
      change (run h tape (p.replay known I S k (insert y A) (T ∪ B) (fun tail => finish (B::tail))) i).queries+
        (p.neighbors y \ T).card ≤ _
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact Nat.add_le_add hrec hU
    next => exact (hend []).trans (Nat.le_add_right ..)

theorem raw_cap_queries {α : Type} (h : Hidden G) (tape : ℕ → Bool) (i cap b D : ℕ)
    (C : Finset ℕ) (hd : ∀ y ∈ C, (p.neighbors y).card ≤ D)
    (failure : Program G α) (hf : (run h tape failure i).queries ≤ b)
    (finish : Finset ℕ → Program G α)
    (hend : ∀ S ⊆ C, S.card ≤ cap → (run h tape (finish S) i).queries ≤ b)
    (ys : List ℕ) (A T : Finset ℕ) (ha : A ⊆ C) (hys : ys.toFinset ⊆ C) (hk : A.card ≤ cap) :
    (run h tape (p.raw cap failure finish ys A T) i).queries ≤ b+(cap-A.card)*D := by
  induction ys generalizing A T with
  | nil => exact (hend A ha hk).trans (Nat.le_add_right ..)
  | cons y ys ih =>
    rw [List.toFinset_cons,insert_subset_iff] at hys
    obtain ⟨hy,hr⟩ := hys
    simp only [raw]
    split
    next hact =>
      split
      next hlt =>
        let U := p.neighbors y \ T
        have hU : U.card ≤ D := (card_le_card sdiff_subset).trans (hd y hy)
        have he : (insert y A).card = A.card+1 := card_insert_of_notMem hact.1
        have hs : cap - A.card = (cap-(insert y A).card)+1 := by omega
        have hrec := ih (insert y A) (T ∪ (U ∩ (p.truth h).good y)) (insert_subset hy ha) hr (by omega)
        rw [p.learn_run _ _ _ _ _ sdiff_subset,hs,Nat.succ_mul,← Nat.add_assoc]
        exact Nat.add_le_add hrec hU
      next => exact hf.trans (Nat.le_add_right ..)
    next => exact ih A T ha hr hk

/-- The fixed-quota branch also has a deterministic 2DK traversal bound, even
on the exceptional tapes that trigger failure immediately before selection K+1. -/
theorem search_cap_queries (h : Hidden G) (tape : ℕ → Bool) (i cap D : ℕ) (I : Finset ℕ)
    (hd : ∀ y ∈ I.image p.col, (p.neighbors y).card ≤ D) :
    let C := I.image p.col
    (run h tape (p.search I cap) i).queries ≤ p.crossCost (I.image p.row) (sortRows C) + 2*(cap*D) := by
  let C := I.image p.col
  have hrec (known : ℕ → Finset ℕ) (S : Finset ℕ) (hs : S ⊆ C) (hc : S.card ≤ cap) :
      (run h tape (p.replay known I S S.card ∅ ∅ fun labels =>
        .done (some (Report.mk S labels))) i).queries ≤ cap*D := by
    have hh := p.replay_degree_queries h tape i 0 D known I S (fun y hy => hd y (hs hy)) S.card ∅ ∅
      (fun labels => .done (some (Report.mk S labels))) (fun _ => le_rfl)
    exact (Nat.zero_add _ ▸ hh).trans (Nat.mul_le_mul_right D hc)
  have hraw (known : ℕ → Finset ℕ) :=
    p.raw_cap_queries h tape i cap (cap*D) D C hd (.done none) (Nat.zero_le _)
      (fun S => p.replay known I S S.card ∅ ∅ (fun labels => .done (some (Report.mk S labels))))
      (hrec known) ((p.view known).topo I C C.card) ∅ ∅ (empty_subset C) (topo_subset ..) (by simp)
  unfold search
  rw [p.cross_run]
  have hh := hraw (fun y => if y ∈ sortRows C then I.image p.row ∩ (p.truth h).good y else ∅)
  simp only [card_empty,Nat.sub_zero] at hh
  change _ + p.crossCost _ (sortRows C) ≤ p.crossCost _ (sortRows C) + 2*(cap*D)
  rw [Nat.add_comm (p.crossCost _ _),two_mul]
  exact Nat.add_le_add_right hh _

end OptimalSorting.SearchProgram.Layout
