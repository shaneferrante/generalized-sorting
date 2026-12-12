import OptimalSorting.OrdinaryVolume
import OptimalSorting.MaskFamily

namespace OptimalSorting.Incidences.Array
open Finset SampleCount Model Independent Mask

variable {n : ℕ} {G : Graph n} (a : Array G)

def highColumns (R W : Finset ℕ) (s : ℕ) :=
  (a.columns R false).filter fun y => s ≤ 2*badDegree W (a.code true) y

def crowded (U H : Finset ℕ) (u s : ℕ) : Prop := s < 8*(a.neighbors U true u ∩ H).card

instance (U H : Finset ℕ) (u s : ℕ) : Decidable (a.crowded U H u s) := by unfold crowded; infer_instance

theorem neighbors_mono {U R : Finset ℕ} (hU : U ⊆ R) (rev : Bool) (y : ℕ) :
    a.neighbors U rev y ⊆ a.neighbors R rev y := image_subset_image (filter_subset_filter _ hU)

/-- For one row each high neighbor has an independent flag tape. Deleting all
incident edges of a flagged column removes it from that row. -/
theorem ordinary_row_overlap (h : Hidden G) (R : Finset ℕ) (hr : R ⊆ a.allSlots)
    (q t k u : ℕ) (hw : 0 < a.width) (d : Tape k (Fin a.width)) :
    let C := a.columns R false
    let H := a.highColumns R (a.allBad h R hr false q) t
    let ε := Real.exp (-(k:ℝ)*(t/(96*a.width:ℝ))/80)
    average (fun w : C → Tape k (Fin a.width) =>
      if a.crowded (a.screeningRemainder h R hr q t (extend C w d)) H u t then (1:ℝ) else 0) ≤
        Real.exp (a.width*ε - Real.log 2*(t/8:ℝ)) := by
  letI : Nonempty (Fin a.width) := Fin.pos_iff_nonempty.mp hw
  let C := a.columns R false
  let W := a.allBad h R hr false q
  let H := a.highColumns R W t
  let T := a.neighbors R true u ∩ H
  let J := (univ : Finset C).filter fun y => y.val ∈ T
  let keep := fun (y : C) (v : Tape k (Fin a.width)) => !(flagBit h (a.columnSlot R hr false q y) t v)
  let ε := Real.exp (-(k:ℝ)*(t/(96*a.width:ℝ))/80)
  have hD : J.card ≤ a.width := calc
    _ = (J.image Subtype.val).card := (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ T.card := card_le_card (by rintro _ hx; obtain ⟨y,hy,rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hy).2)
    _ ≤ (a.neighbors R true u).card := card_le_card inter_subset_left
    _ ≤ _ := a.degree R hr true u hw
  have hkeep (y : C) (hy : y ∈ J) : average (fun v => if keep y v then (1:ℝ) else 0) ≤ ε := by
    have hh : y.val ∈ H := (mem_inter.mp (mem_filter.mp hy).2).2
    have hbit := (a.flag_probability h R hr q y t k hw).2 (mem_filter.mp hh).2
    have he (v : Tape k (Fin a.width)) : (if keep y v then (1:ℝ) else 0) =
        if flagBit h (a.columnSlot R hr false q y) t v then 0 else 1 := by
      dsimp only [keep]; cases flagBit h (a.columnSlot R hr false q y) t v <;> rfl
    simpa only [he] using hbit
  have htail := survivor_tail J keep ε (t/8:ℝ) hkeep
  apply le_trans (b := average _) _ (htail.trans (Real.exp_le_exp.mpr (by gcongr)))
  apply average_mono
  intro w
  let U := a.screeningRemainder h R hr q t (extend C w d)
  let Y := a.neighbors U true u ∩ H
  let S := J.filter fun y => keep y (w y)
  have sub : Y ⊆ S.image Subtype.val := by
    intro y hy
    obtain ⟨hn,hH⟩ := mem_inter.mp hy
    have hyC : y ∈ C := (mem_filter.mp hH).1
    have hv : y ∈ a.neighbors R true u := a.neighbors_mono (filter_subset ..) true u hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    have hjU := (mem_filter.mp hj).1
    have hflag := (mem_filter.mp hjU).2
    refine mem_image.mpr ⟨⟨_,hyC⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mem_inter.mpr ⟨hv,hH⟩⟩,?_⟩,rfl⟩
    simpa [extend,hyC,keep] using hflag
  have hc := (card_le_card sub).trans card_image_le
  change (if a.crowded U H u t then (1:ℝ) else 0) ≤ if t/8 ≤ (S.card:ℝ) then 1 else 0
  split
  next hot =>
    have hh : (t:ℝ) < 8*(Y.card:ℝ) := by exact_mod_cast hot
    have hh' : (Y.card:ℝ) ≤ S.card := by exact_mod_cast hc
    rw [if_pos (by linarith : (t/8:ℝ) ≤ S.card)]
  next => split <;> norm_num

theorem ordinary_overlap (h : Hidden G) (R : Finset ℕ) (hr : R ⊆ a.allSlots)
    (q t k : ℕ) (hw : 0 < a.width) (d : Tape k (Fin a.width)) :
    let C := a.columns R false
    let H := a.highColumns R (a.allBad h R hr false q) t
    let ε := Real.exp (-(k:ℝ)*(t/(96*a.width:ℝ))/80)
    average (fun w : C → Tape k (Fin a.width) => if ∃ u ∈ a.columns R true,
      a.crowded (a.screeningRemainder h R hr q t (extend C w d)) H u t then (1:ℝ) else 0) ≤
        (a.columns R true).card * Real.exp (a.width*ε - Real.log 2*(t/8:ℝ)) := by
  apply (union_bound (a.columns R true) _).trans
  exact (sum_le_sum (fun u _ => a.ordinary_row_overlap h R hr q t k u hw d)).trans_eq (by simp)

end OptimalSorting.Incidences.Array
