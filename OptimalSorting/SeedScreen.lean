import OptimalSorting.OrdinaryVolume

namespace OptimalSorting.Incidences.Array
open Finset Model SampleCount Mask CrossCost Independent
variable {n : ℕ} {G : Graph n} (a : Array G)

abbrev SeedTape (D k : ℕ) := Fin D × Tape k (Fin D)

/-- The marking draws inspect the public incidence list and make no comparison. -/
def markAt (R : Finset ℕ) (y : ℕ) (z : Fin a.width) : Option ℕ :=
  (a.column false y)[z.val]?.bind fun j => if j ∈ R then some (a.code false j) else none

def marks (R : Finset ℕ) (y : ℕ) {k : ℕ} (w : Tape k (Fin a.width)) :=
  ((List.ofFn w).filterMap (a.markAt R y)).toFinset

theorem marks_card (R : Finset ℕ) (y : ℕ) {k : ℕ} (w : Tape k (Fin a.width)) :
    (a.marks R y w).card ≤ k :=
  (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans_eq (List.length_ofFn (f := w)))

theorem mem_marks (R : Finset ℕ) (y u : ℕ) {k : ℕ} (w : Tape k (Fin a.width)) :
    u ∈ a.marks R y w ↔ ∃ j, a.markAt R y (w j) = some u := by
  simp only [marks,List.mem_toFinset,List.mem_filterMap,List.mem_ofFn]
  constructor
  · rintro ⟨_,⟨j,rfl⟩,hm⟩; exact ⟨j,hm⟩
  · rintro ⟨j,hm⟩; exact ⟨_,⟨j,rfl⟩,hm⟩

def seeded (h : Hidden G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (q : ℕ) {k : ℕ}
    (w : ℕ → SeedTape a.width k) :=
  (a.columns R false).filter fun y => bad h (a.columnSlot R hr false q y) (w y).1

def afterSeeds (R S : Finset ℕ) {k : ℕ} (w : ℕ → SeedTape a.width k) :=
  let marked := S.biUnion fun y => a.marks R y (w y).2
  R.filter fun j => a.code true j ∉ S ∧ a.code false j ∉ marked

def seedColumns {D : ℕ} (s : ℕ → Slots G (Fin D)) (draw : ℕ → Fin D) :
    List ℕ → Finset ℕ → Program G (Finset ℕ)
  | [], S => .done S
  | y::ys, S =>
    match s y (draw y) with
    | none => seedColumns s draw ys S
    | some (e,dir) => .ask e fun b => seedColumns s draw ys (if b = dir then S else insert y S)

theorem seedColumns_run {D : ℕ} (h : Hidden G) (tape : ℕ → Bool) (i : ℕ)
    (s : ℕ → Slots G (Fin D)) (draw : ℕ → Fin D) (ys : List ℕ) (S : Finset ℕ) :
    let r := run h tape (seedColumns s draw ys S) i
    r.value = S ∪ (ys.toFinset.filter fun y => bad h (s y) (draw y)) ∧
      r.queries ≤ ys.length ∧ r.bits = 0 := by
  induction ys generalizing S with
  | nil => simp [seedColumns,run]
  | cons y ys ih =>
    cases he : s y (draw y) with
    | none =>
      obtain ⟨hv,hq,hb⟩ := ih S
      simp [seedColumns,he,filter_insert,bad,hv,hb]; omega
    | some ea =>
      obtain ⟨e,dir⟩ := ea
      by_cases hd : h.answer e = dir
      · obtain ⟨hv,hq,hb⟩ := ih S; simp [seedColumns,he,filter_insert,bad,run,hd,hv,hb,hq]
      · obtain ⟨hv,hq,hb⟩ := ih (insert y S); simp [seedColumns,he,filter_insert,bad,run,hd,hv,hb,hq]

def seedScreen (R : Finset ℕ) (hr : R ⊆ a.allSlots) (q : ℕ) {k : ℕ} (w : ℕ → SeedTape a.width k) :=
  (seedColumns (a.columnSlot R hr false q) (fun y => (w y).1) (SearchProgram.Layout.sortRows (a.columns R false)) ∅).bind
    (fun S => Program.done (a.afterSeeds R S w))

theorem seedScreen_run (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) (R : Finset ℕ)
    (hr : R ⊆ a.allSlots) (q : ℕ) {k : ℕ} (w : ℕ → SeedTape a.width k) :
    let r := run h tape (a.seedScreen R hr q w) i
    r.value = a.afterSeeds R (a.seeded h R hr q w) w ∧ r.queries ≤ (a.columns R false).card ∧ r.bits = 0 := by
  have hh := seedColumns_run h tape i (a.columnSlot R hr false q) (fun y => (w y).1)
    (SearchProgram.Layout.sortRows (a.columns R false)) ∅
  simp only [SearchProgram.Layout.sortRows,sort_toFinset,length_sort,empty_union] at hh
  simp only [seedScreen,run_bind,run,Nat.add_zero,SearchProgram.Layout.sortRows,hh.1,seeded]
  exact ⟨trivial,hh.2⟩

theorem star_union_le (R : Finset ℕ) (hr : R ⊆ a.allSlots) (side : Bool) (S : Finset ℕ) (hw : 0 < a.width) :
    (R.filter (fun j => a.code side j ∈ S)).card ≤ S.card*a.width := by
  let F := R.filter fun j => a.code side j ∈ S
  change F.card ≤ _
  rw [card_eq_sum_card_fiberwise (s := F) (t := S) (f := a.code side) (fun j hj => (mem_filter.mp hj).2)]
  apply (sum_le_sum (g := fun _ => a.width) (fun y _ =>
    DegreeSplit.degree_le a.allSlots F ((filter_subset ..).trans hr) (a.vertex side) hw y)).trans_eq
  simp

theorem seed_volume (R : Finset ℕ) (hr : R ⊆ a.allSlots) (S : Finset ℕ) {k : ℕ}
    (w : ℕ → SeedTape a.width k) (hw : 0 < a.width) :
    (R \ a.afterSeeds R S w).card ≤ ((1+k)*a.width)*S.card := by
  let M := S.biUnion fun y => a.marks R y (w y).2
  have hm : M.card ≤ S.card*k := card_biUnion_le.trans ((sum_le_sum fun y (_ : y ∈ S) =>
    a.marks_card R y (w y).2).trans_eq (by simp))
  let X := R.filter fun j => a.code true j ∈ S
  let Y := R.filter fun j => a.code false j ∈ M
  have hs : R \ a.afterSeeds R S w ⊆ X ∪ Y := by
    intro j hj
    obtain ⟨hj,hh⟩ := mem_sdiff.mp hj
    simp only [afterSeeds,mem_filter,hj,true_and,not_and,not_not] at hh
    by_cases h : a.code true j ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,hh h⟩)
  have hcard := (card_le_card hs).trans (card_union_le X Y)
  have hx := a.star_union_le R hr true S hw
  have hy := (a.star_union_le R hr false M hw).trans (Nat.mul_le_mul_right a.width hm)
  exact hcard.trans ((Nat.add_le_add hx hy).trans_eq (by ring))

theorem seed_mean (h : Hidden G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (q y k : ℕ) (hw : 0 < a.width) :
    average (fun v : SeedTape a.width k => if bad h (a.columnSlot R hr false q y) v.1 then (1:ℝ) else 0) =
      badDegree (a.allBad h R hr false q) (a.code true) y /(a.width:ℝ) := by
  letI : Nonempty (Fin a.width) := Fin.pos_iff_nonempty.mp hw
  let S := badSet h (a.columnSlot R hr false q y)
  rw [Coarse.average_pair]
  change (average fun z : Fin a.width => average (fun _ : Tape k (Fin a.width) =>
    if bad h (a.columnSlot R hr false q y) z then (1:ℝ) else 0)) = _
  simp_rw [average_const]
  have hh := indicator_mean S
  rw [mass,Fintype.card_fin] at hh
  have hc : S.card = badDegree (a.allBad h R hr false q) (a.code true) y := a.column_degree h R hr false q y hw
  rw [hc] at hh
  simpa only [S,badSet,mem_filter,mem_univ,true_and] using hh

theorem seeded_deferred (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) (R : Finset ℕ) (hr : R ⊆ a.allSlots)
    (q k : ℕ) (hw : 0 < a.width) (d : SeedTape a.width k) :
    let C := a.columns R false
    average (fun w : C → SeedTape a.width k =>
      ((R \ (run h tape (a.seedScreen R hr q (extend C w d)) i).value).card:ℝ)) ≤
      (1+k:ℝ)*(a.allBad h R hr false q).card := by
  letI : Nonempty (Fin a.width) := Fin.pos_iff_nonempty.mp hw
  let C := a.columns R false
  let W := a.allBad h R hr false q
  let S := fun w : C → SeedTape a.width k => a.seeded h R hr q (extend C w d)
  have hsum : ∑ y ∈ C, badDegree W (a.code true) y = W.card :=
    (card_eq_sum_card_fiberwise (f := a.code true) (fun j hj => mem_image_of_mem _
      (a.eligible_subset h R _ hr false q _ hj))).symm
  have hmean : average (fun w => ((S w).card:ℝ)) = W.card/(a.width:ℝ) := by
    simp only [S,seeded,card_filter,Nat.cast_sum,apply_ite (Nat.cast : ℕ → ℝ),Nat.cast_one,Nat.cast_zero,average_sum]
    rw [← hsum,Nat.cast_sum,Finset.sum_div]
    apply sum_congr rfl
    intro y hy
    let f := fun v : SeedTape a.width k => if bad h (a.columnSlot R hr false q y) v.1 then (1:ℝ) else 0
    change average (fun w : C → SeedTape a.width k => f ((extend C w d) y)) = _
    have hyC : y ∈ C := hy
    simp only [extend,dif_pos hyC,marginal]
    exact a.seed_mean h R hr q y k hw
  have hlocal (w : C → SeedTape a.width k) :
      ((R \ (run h tape (a.seedScreen R hr q (extend C w d)) i).value).card:ℝ) ≤
        ((1+k:ℝ)*a.width)*(S w).card := by
    rw [(a.seedScreen_run h tape i R hr q _).1]
    exact_mod_cast a.seed_volume R hr (S w) (extend C w d) hw
  have hh := average_mono _ _ hlocal
  rw [average_mul,hmean] at hh
  have hd : (a.width:ℝ) ≠ 0 := by positivity
  apply hh.trans_eq
  field_simp; rfl

end OptimalSorting.Incidences.Array
