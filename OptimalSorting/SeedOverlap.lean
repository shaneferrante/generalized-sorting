import OptimalSorting.SeedScreen
import OptimalSorting.OrdinaryOverlap

namespace OptimalSorting.Incidences.Array
open Finset SampleCount Independent Model Mask CrossCost
variable {n : ℕ} {G : Graph n} (a : Array G)

/-- Every public neighbor has an actual marking offset in the original padded list. -/
theorem mark_witness (R : Finset ℕ) (hr : R ⊆ a.allSlots) (y u : ℕ)
    (hw : 0 < a.width) (hu : y ∈ a.neighbors R true u) :
    ∃ z : Fin a.width, a.markAt R y z = some u := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  obtain ⟨hR,hu⟩ := mem_filter.mp hj
  have hm : j ∈ a.column false (a.code true j) :=
    (mem_sort _).mpr (mem_filter.mpr ⟨hr hR,rfl⟩)
  refine ⟨⟨_,(List.idxOf_lt_length_iff.mpr hm).trans_le (a.column_size _ _ hw)⟩,?_⟩
  simpa only [markAt,List.getElem?_idxOf hm,Option.bind_some,if_pos hR,Option.some.injEq] using hu

private theorem mean_complement {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    average (fun v => 1 - f v) = 1 - average f := by
  simp_rw [show ∀ x : ℝ, 1-x = 1+(-1)*x by intro x; ring, average_add,average_mul,average_const]

theorem miss_offset {D : ℕ} (z : Fin D) (k : ℕ) :
    average (fun w : Tape k (Fin D) => if ∀ i, w i ≠ z then (1:ℝ) else 0) = (1-1/(D:ℝ))^k := by
  letI : Nonempty (Fin D) := ⟨z⟩
  have hsingle := indicator_mean ({z} : Finset (Fin D))
  simp only [mem_singleton,mass,card_singleton,Nat.cast_one,Fintype.card_fin] at hsingle
  have he (x : Fin D) : (if x ≠ z then (1:ℝ) else 0) = 1-(if x=z then 1 else 0) := by
    by_cases h : x=z <;> simp [h]
  have hav : average (fun x : Fin D => if x ≠ z then (1:ℝ) else 0) = 1-1/(D:ℝ) := by
    simp_rw [he]
    rw [mean_complement,hsingle]
  have hh := average_product (fun (_ : Fin k) (x : Fin D) => if x ≠ z then (1:ℝ) else 0)
  simp only [Fintype.prod_boole,hav,prod_const,card_univ,Fintype.card_fin] at hh
  refine Eq.trans ?_ hh
  congr 1; funext w
  by_cases he : ∀ i, w i ≠ z <;> simp [he]

theorem mark_probability_lower {D k : ℕ} (hD : 0 < D) (hk : k ≤ D) :
    (k:ℝ)/(2*D) ≤ 1-(1-1/(D:ℝ))^k := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hd' : (0:ℝ) < D := by positivity
  let x := (k:ℝ)/D
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 1 := (div_le_one hd').mpr (by exact_mod_cast hk)
  have hh : (1-1/(D:ℝ))^k ≤ Real.exp (-x) := by
    rw [show -x = (k:ℝ)*(-(1/(D:ℝ))) by dsimp [x]; ring,Real.exp_nat_mul]
    apply pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hd').mpr hd))
    linarith [Real.add_one_le_exp (-(1/(D:ℝ)))]
  have hxpos : 0 < 1+x := by linarith
  have hu : Real.exp (-x) ≤ 1/(1+x) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le hxpos (by linarith [Real.add_one_le_exp x])
  have hv : 1/(1+x) ≤ 1-x/2 := (div_le_iff₀ hxpos).mpr (by nlinarith [mul_le_mul_of_nonneg_left hx' hx])
  calc
    _ = x/2 := by dsimp [x]; ring
    _ ≤ _ := by linarith

/-- The seed and the marking offsets are independent even in a column whose
number of live neighbors is strictly smaller than its padded width. -/
theorem seed_keep_probability (h : Hidden G) (R : Finset ℕ) (hr : R ⊆ a.allSlots)
    (q s k u y : ℕ) (hw : 0 < a.width) (hk : k ≤ a.width)
    (hy : y ∈ a.neighbors R true u ∩ a.highColumns R (a.allBad h R hr false q) s) :
    average (fun v : SeedTape a.width k => if bad h (a.columnSlot R hr false q y) v.1 ∧
      u ∈ a.marks R y v.2 then (0:ℝ) else 1) ≤ Real.exp (-(s:ℝ)*k/(4*(a.width:ℝ)^2)) := by
  letI : Nonempty (Fin a.width) := Fin.pos_iff_nonempty.mp hw
  obtain ⟨z,hz⟩ := a.mark_witness R hr y u hw (mem_inter.mp hy).1
  let b := badDegree (a.allBad h R hr false q) (a.code true) y
  let badSeed := fun v => bad h (a.columnSlot R hr false q y) v
  let p := fun x : Fin a.width => if badSeed x then (1:ℝ) else 0
  let m := fun w : Tape k (Fin a.width) => if ∀ i, w i ≠ z then (1:ℝ) else 0
  have hm : average m = (1-1/(a.width:ℝ))^k := miss_offset z k
  have hp : average p = b/(a.width:ℝ) := by
    have hh := a.seed_mean h R hr q y k hw
    rw [Coarse.average_pair] at hh
    change average (fun x => average (fun _ : Tape k (Fin a.width) => p x)) = _ at hh
    simpa only [average_const] using hh
  have hpoint (v : SeedTape a.width k) :
      (if badSeed v.1 ∧ u ∈ a.marks R y v.2 then (0:ℝ) else 1) ≤ 1 - p v.1*(1-m v.2) := by
    by_cases hmark : ∀ i, v.2 i ≠ z
    · simp only [p,m,if_pos hmark,sub_self,mul_zero,sub_zero]; split <;> norm_num
    · obtain ⟨i,hi⟩ := not_forall.mp hmark
      have hm' : u ∈ a.marks R y v.2 := (a.mem_marks ..).mpr ⟨i,(not_not.mp hi) ▸ hz⟩
      cases he : badSeed v.1 <;> simp [he,p,m,hm',hmark]
  have hh := average_mono _ _ hpoint
  have hsplit := Coarse.average_pair (fun v : SeedTape a.width k => p v.1*(1-m v.2))
  rw [mean_complement,hsplit] at hh
  change _ ≤ 1 - average (fun x => average (fun w : Tape k (Fin a.width) => p x*(1-m w))) at hh
  simp_rw [average_mul,mean_complement,hm] at hh
  rw [show (fun x => p x * (1-(1-1/(a.width:ℝ))^k)) = fun x => (1-(1-1/(a.width:ℝ))^k) * p x by funext; ring,
    average_mul,hp] at hh
  have hD : (0:ℝ) < a.width := by positivity
  have hb : (s:ℝ) ≤ 2*b := by exact_mod_cast (mem_filter.mp (mem_inter.mp hy).2).2
  have hratio : (s:ℝ)/(2*a.width) ≤ b/a.width := by
    rw [show (s:ℝ)/(2*a.width) = (s/2)/a.width by ring]
    gcongr; linarith
  have ha := mul_le_mul (mark_probability_lower hw hk) hratio (by positivity) ((by positivity : (0:ℝ) ≤ k/(2*a.width)).trans (mark_probability_lower hw hk))
  apply hh.trans
  have he := Real.add_one_le_exp (-(s:ℝ)*k/(4*(a.width:ℝ)^2))
  rw [show (k:ℝ)/(2*a.width)*(s/(2*a.width)) = (s:ℝ)*k/(4*(a.width:ℝ)^2) by ring] at ha
  apply le_trans _ he
  rw [show -(s:ℝ)*k/(4*(a.width:ℝ)^2) = -(s*k/(4*(a.width:ℝ)^2)) by ring]
  linarith only [ha]


/-- A surviving crowded row was missed by every one of its original high
neighbors. The column tapes factor over precisely this fixed family. -/
theorem seeded_row_overlap (h : Hidden G) (R : Finset ℕ) (hr : R ⊆ a.allSlots)
    (q s k u : ℕ) (hw : 0 < a.width) (hk : k ≤ a.width) (d : SeedTape a.width k) :
    let C := a.columns R false
    let H := a.highColumns R (a.allBad h R hr false q) s
    average (fun w : C → SeedTape a.width k =>
      let mt := extend C w d
      if a.crowded (a.afterSeeds R (a.seeded h R hr q mt) mt) H u s then (1:ℝ) else 0) ≤
        Real.exp (-(k:ℝ)*s^2/(32*(a.width:ℝ)^2)) := by
  letI : Nonempty (Fin a.width) := Fin.pos_iff_nonempty.mp hw
  let C := a.columns R false
  let H := a.highColumns R (a.allBad h R hr false q) s
  let T := a.neighbors R true u ∩ H
  let J := (univ : Finset C).filter fun y => y.val ∈ T
  let kept := fun (y : C) (v : SeedTape a.width k) =>
    ¬(bad h (a.columnSlot R hr false q y) v.1 ∧ u ∈ a.marks R y v.2)
  let f := fun (y : C) (v : SeedTape a.width k) => if kept y v then (1:ℝ) else 0
  let t := (s:ℝ)*k/(4*(a.width:ℝ)^2)
  let U := fun w : C → SeedTape a.width k =>
    a.afterSeeds R (a.seeded h R hr q (extend C w d)) (extend C w d)
  have hsub (w) : a.neighbors (U w) true u ∩ H ⊆ T :=
    inter_subset_inter (a.neighbors_mono (filter_subset ..) true u) (Subset.refl H)
  by_cases small : 8*T.card ≤ s
  · have hc (w) : ¬ a.crowded (U w) H u s := by
      have hh := card_le_card (hsub w); unfold crowded; omega
    change average (fun w => if a.crowded (U w) H u s then (1:ℝ) else 0) ≤ _
    simp only [if_neg (hc _),average_const]; positivity
  have hcard : J.card = T.card := by
    have hh : J.image Subtype.val = T := by
      ext y; constructor
      · intro hy; obtain ⟨z,hz,rfl⟩ := mem_image.mp hy; exact (mem_filter.mp hz).2
      · intro hy
        have hyC : y ∈ C := (mem_filter.mp (mem_inter.mp hy).2).1
        exact mem_image.mpr ⟨⟨y,hyC⟩,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
    rw [← hh,card_image_of_injective _ Subtype.val_injective]
  have hpoint (w) : (if a.crowded (U w) H u s then (1:ℝ) else 0) ≤ ∏ y ∈ J, f y (w y) := by
    change _ ≤ ∏ y ∈ J, if kept y (w y) then (1:ℝ) else 0
    rw [prod_boole]
    split
    next hot =>
      have hh : 0 < (a.neighbors (U w) true u ∩ H).card := by unfold crowded at hot; omega
      obtain ⟨x,hx⟩ := card_pos.mp hh
      obtain ⟨j,hj,_⟩ := mem_image.mp (mem_inter.mp hx).1
      obtain ⟨hj,hu⟩ := mem_filter.mp hj
      change a.code false j = u at hu
      have hclear := (mem_filter.mp hj).2.2
      have hall (y : C) (_hy : y ∈ J) : kept y (w y) := by
        rintro ⟨hs,hm⟩
        apply hclear
        apply mem_biUnion.mpr
        refine ⟨y.val,mem_filter.mpr ⟨y.property,?_⟩,?_⟩
        · simpa only [extend,dif_pos y.property] using hs
        · simpa only [hu,extend,dif_pos y.property] using hm
      rw [if_pos hall]
    next => split <;> norm_num
  have hmean (y : C) (hy : y ∈ J) : average (f y) ≤ Real.exp (-t) := by
    simpa only [f,kept,ite_not,t,neg_div,neg_mul] using
      a.seed_keep_probability h R hr q s k u y hw hk (mem_filter.mp hy).2
  have hh := average_mono _ _ hpoint
  rw [average_product_on] at hh
  apply hh.trans
  calc
    _ ≤ ∏ _y ∈ J, Real.exp (-t) := by
      apply prod_le_prod _ hmean
      intro y _; unfold average
      exact div_nonneg (sum_nonneg fun v _ => by dsimp only [f]; split <;> norm_num) (by positivity)
    _ = Real.exp (-(J.card:ℝ)*t) := by rw [prod_const,show -(J.card:ℝ)*t = (J.card:ℝ)*(-t) by ring,Real.exp_nat_mul]
    _ ≤ _ := Screening.seeded_survival k a.width s J.card (by positivity) (by positivity) (by positivity)
      (by have hj : s ≤ 8*J.card := by rw [hcard]; omega
          have hj' : (s:ℝ) ≤ 8*(J.card:ℝ) := by exact_mod_cast hj
          linarith) t le_rfl

/-- Union bound on the live rows for the actual seeded screening program. -/
theorem seeded_overlap (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R : Finset ℕ) (hr : R ⊆ a.allSlots)
    (q s k : ℕ) (hw : 0 < a.width) (hk : k ≤ a.width) (d : SeedTape a.width k) :
    let C := a.columns R false
    let H := a.highColumns R (a.allBad h R hr false q) s
    average (fun w : C → SeedTape a.width k => if ∃ u ∈ a.columns R true,
      a.crowded (run h bits (a.seedScreen R hr q (extend C w d)) i).value H u s then (1:ℝ) else 0) ≤
        (a.columns R true).card * Real.exp (-(k:ℝ)*s^2/(32*(a.width:ℝ)^2)) := by
  simp_rw [(a.seedScreen_run h bits i R hr q _).1]
  apply (union_bound (a.columns R true) _).trans
  exact (sum_le_sum (fun u _ => a.seeded_row_overlap h R hr q s k u hw hk d)).trans_eq (by simp)

end OptimalSorting.Incidences.Array
