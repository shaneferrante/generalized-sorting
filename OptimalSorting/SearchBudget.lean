import OptimalSorting.SearchCap

namespace OptimalSorting.Incidences.Array
open Finset Model SearchProgram Layout Mask SampleCount CrossCost
variable {n : ℕ} {G : Graph n} (a : Array G)

noncomputable def crossBound (R P E : Finset ℕ) (rev : Bool) (N : ℕ) : ℝ :=
  N*(E.card/(P.card:ℝ)) + (N:ℝ)*((N:ℝ)-1)/(P.card:ℝ)^2 *
    ∑ j ∈ R, (badDegree E (a.code rev) (a.code rev j):ℝ) * badDegree E (a.code (!rev)) (a.code (!rev) j)

def inside (P W : Finset ℕ) := (univ : Finset P).filter (fun j => j.val ∈ W)

theorem inside_mean (P W : Finset ℕ) (hP : P.Nonempty) (hW : W ⊆ P) (N : ℕ) :
    average (fun w : Tape N P => (hits (inside P W) w : ℝ)) = N*(W.card/(P.card:ℝ)) := by
  letI : Nonempty P := hP.to_subtype
  have he : (inside P W).image Subtype.val = W := by
    ext j; simp only [inside,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨x,hx,rfl⟩; exact hx
    · exact fun hj => ⟨⟨j,hW hj⟩,hj,rfl⟩
  have hc : (inside P W).card = W.card :=
    (card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg card he)
  rw [mean_hits, mass,hc,Fintype.card_coe]

theorem observations_le_hits (P E : Finset ℕ) {N : ℕ} (w : Tape N P) :
    (observed P w ∩ E).card ≤ hits (inside P E) w := by
  let H := univ.filter fun j => w j ∈ inside P E
  have he : H.image (fun j => (w j).val) = observed P w ∩ E := by
    ext j; simp only [H,inside,observed,mem_inter,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,rfl⟩,hi⟩
    · rintro ⟨⟨i,rfl⟩,hi⟩; exact ⟨i,hi,rfl⟩
  rw [← he]; exact card_image_le

theorem eligible_subset (h : Hidden G) (R P : Finset ℕ) (hr : R ⊆ a.allSlots)
    (rev : Bool) (q : ℕ) (neg : ℕ → Bool) :
    (a.layout R hr rev q).eligible h R P neg ⊆ R := by
  intro j hj
  obtain ⟨_,hj,_,_⟩ := (a.eligible_at h R P hr rev q neg).mp hj
  exact hj

/-- Query count from block entry with fixed mask tapes. The remainder of the
traversal can be charged by either of the two bounds proved below. -/
theorem masked_budget (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (hp : R ⊆ P) (hP : P.Nonempty) (rev : Bool) (q t K N k : ℕ)
    (mt : ℕ → Tape k (Fin a.width)) (c : Tape N P → ℝ)
    (hc : ∀ w : Tape N P,
      let p := a.layout R hr rev q
      let neg := negativeMask h (a.columnSlot R hr rev q) t mt
      let I := observed P w ∩ p.eligible h R P neg
      ((run h tape (p.search I K) i).queries : ℝ) ≤ p.crossCost (I.image p.row) (sortRows (I.image p.col))+c w) :
    let p := a.layout R hr rev q
    let E := p.eligible h R P (negativeMask h (a.columnSlot R hr rev q) t mt)
    let W := a.allBad h R hr rev q
    average (fun w : Tape N P => ((run h tape (a.masked R P hr rev q t K mt w) i).queries : ℝ)) ≤
      a.crossBound R P E rev N + average c + N + k*(N*(W.card/(P.card:ℝ))) := by
  letI : Nonempty P := hP.to_subtype
  let p := a.layout R hr rev q
  let neg := negativeMask h (a.columnSlot R hr rev q) t mt
  let E := p.eligible h R P neg
  let W := a.allBad h R hr rev q
  let I := fun w : Tape N P => observed P w ∩ E
  let cross := fun w => (p.crossCost ((I w).image p.row) (sortRows ((I w).image p.col)) : ℝ)
  have hW : W ⊆ P := (a.eligible_subset h R _ hr rev q _).trans hp
  have hlocal (w : Tape N P) :
      ((run h tape (a.masked R P hr rev q t K mt w) i).queries : ℝ) ≤
        (cross w+c w)+N+(k:ℝ)*(hits (inside P W) w) := by
    have hh := (a.masked_run h tape i R P hr rev q t K mt w).2.2
    have hh' : ((run h tape (a.masked R P hr rev q t K mt w) i).queries : ℝ) ≤
        ((run h tape (p.search (I w) K) i).queries:ℝ)+N+(k:ℝ)*hits (inside P W) w := by exact_mod_cast hh
    exact hh'.trans (add_le_add_right (add_le_add_right (hc w) _) _)
  have hsum := average_mono _ _ hlocal
  rw [average_add,average_add,average_add,average_const,average_mul,inside_mean _ _ hP hW] at hsum
  have hcross : average cross ≤ a.crossBound R P E rev N :=
    a.physical_cross_bound R P E hr hP (a.eligible_subset h R P hr rev q neg) (filter_subset ..) rev q N
  exact hsum.trans (by gcongr)

theorem fixed_quota_queries (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (hp : R ⊆ P) (hP : P.Nonempty) (rev : Bool) (q t K N k : ℕ)
    (hw : 0 < a.width) (mt : ℕ → Tape k (Fin a.width)) :
    let p := a.layout R hr rev q
    let E := p.eligible h R P (negativeMask h (a.columnSlot R hr rev q) t mt)
    let W := a.allBad h R hr rev q
    average (fun w : Tape N P => ((run h tape (a.masked R P hr rev q t K mt w) i).queries : ℝ)) ≤
      a.crossBound R P E rev N + (2*(K*a.width):ℕ) + N + k*(N*(W.card/(P.card:ℝ))) := by
  letI : Nonempty P := hP.to_subtype
  refine (a.masked_budget h tape i R P hr hp hP rev q t K N k mt (fun _ => ((2*(K*a.width):ℕ):ℝ)) ?_).trans_eq ?_
  · intro w
    let p := a.layout R hr rev q
    let I := observed P w ∩ p.eligible h R P (negativeMask h (a.columnSlot R hr rev q) t mt)
    have hh := p.search_cap_queries h tape i K a.width I (fun y _ => a.degree R hr rev y hw)
    dsimp only at hh ⊢
    exact_mod_cast hh
  · rw [average_const]

theorem sparse_queries (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (hp : R ⊆ P) (hP : P.Nonempty) (rev : Bool) (q t K N k s : ℕ)
    (hw : 0 < a.width) (hn : a.edges.length ≤ n*a.width) (mt : ℕ → Tape k (Fin a.width))
    (hok : ∀ y, negativeMask h (a.columnSlot R hr rev q) t mt y = true →
      badDegree (a.allBad h R hr rev q) (a.code (!rev)) y ≤ s) :
    let p := a.layout R hr rev q
    let E := p.eligible h R P (negativeMask h (a.columnSlot R hr rev q) t mt)
    let W := a.allBad h R hr rev q
    average (fun w : Tape N P => ((run h tape (a.masked R P hr rev q t K mt w) i).queries : ℝ)) ≤
      a.crossBound R P E rev N + 2*(2*(n:ℝ)+s*(N*(E.card/(P.card:ℝ)))) + N +
        k*(N*(W.card/(P.card:ℝ))) := by
  letI : Nonempty P := hP.to_subtype
  let p := a.layout R hr rev q
  let neg := negativeMask h (a.columnSlot R hr rev q) t mt
  let E := p.eligible h R P neg
  let L := R.image p.row
  have hL : L.card ≤ 2*n := a.copies R hr rev hw hn
  let c := fun w : Tape N P => 2*(2*(n:ℝ)+s*(hits (inside P E) w:ℝ))
  have hmean : average c = 2*(2*(n:ℝ)+s*(N*(E.card/(P.card:ℝ)))) := by
    unfold c; rw [average_mul,average_add,average_const,average_mul,inside_mean P E hP (show E ⊆ P from filter_subset ..)]
  refine (a.masked_budget h tape i R P hr hp hP rev q t K N k mt c ?_).trans_eq ?_
  · intro w
    let I := observed P w ∩ E
    let C := I.image p.col
    have hC : C.card ≤ hits (inside P E) w := card_image_le.trans (observations_le_hits P E w)
    have hrow : ∀ y ∈ C, p.neighbors y ⊆ L := fun y _ => image_subset_image (filter_subset ..)
    have hs (y : ℕ) (hy : y ∈ C) : (p.neighbors y \ (p.truth h).good y).card ≤ s := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨_,_,_,hh⟩ := (a.eligible_at h R P hr rev q neg).mp (mem_inter.mp hj).2
      exact (a.column_bad_rows h R hr rev q _).le.trans (hok _ hh)
    have hsum : (∑ y ∈ C, (p.neighbors y \ (p.truth h).good y).card) ≤ s*hits (inside P E) w := calc
      _ ≤ ∑ _y ∈ C, s := sum_le_sum hs
      _ = s*C.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left s hC
    have hh := (p.search_queries h tape i K I L hrow).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add hL hsum)) _)
    dsimp only [c]; exact_mod_cast hh
  · rw [hmean]

end OptimalSorting.Incidences.Array
