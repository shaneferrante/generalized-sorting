import OptimalSorting.OrdinaryScreen

namespace OptimalSorting.Incidences.Array
open Finset SampleCount Model SearchProgram Layout Independent Mask

variable {n : ℕ} {G : Graph n} (a : Array G)

def invalidMask (b s : ℕ) (negative : Bool) : Prop :=
  (negative = false ∧ 2*b < s) ∨ (negative = true ∧ s < b)

instance (b s : ℕ) (v : Bool) : Decidable (invalidMask b s v) := by unfold invalidMask; infer_instance

/-- Any fixed index set containing the current occupied columns can provide the
independent tapes. Thus the index set can be chosen before either pass starts. -/
theorem masks_failure (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R : Finset ℕ)
    (hr : R ⊆ a.allSlots) (rev : Bool) (q s k : ℕ) (hw : 0 < a.width)
    (C : Finset ℕ) (hC : a.columns R rev ⊆ C) (d : Tape k (Fin a.width)) :
    let W := a.allBad h R hr rev q
    average (fun w : C → Tape k (Fin a.width) =>
      let neg := negativeMask h (a.columnSlot R hr rev q) s (extend C w d)
      if ∃ y ∈ a.columns R rev, invalidMask (badDegree W (a.code (!rev)) y) s (neg y)
      then (1:ℝ) else 0) ≤ (a.columns R rev).card * Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80) := by
  letI : Nonempty (Fin a.width) := Fin.pos_iff_nonempty.mp hw
  let W := a.allBad h R hr rev q
  let event := fun y (w : C → Tape k (Fin a.width)) =>
    invalidMask (badDegree W (a.code (!rev)) y) s
      (negativeMask h (a.columnSlot R hr rev q) s (extend C w d) y)
  apply (union_bound (a.columns R rev) event).trans
  calc
    _ ≤ ∑ _y ∈ a.columns R rev, Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80) := by
      apply sum_le_sum
      intro y hy
      let z : C := ⟨y,hC hy⟩
      let single := fun v : Tape k (Fin a.width) =>
        let pos := (run h bits (positive (a.columnSlot R hr rev q y) s v) i).value
        if (pos = true ∧ 2*badDegree W (a.code (!rev)) y < s) ∨
          (pos = false ∧ s < badDegree W (a.code (!rev)) y) then (1:ℝ) else 0
      have he (w : C → Tape k (Fin a.width)) : (if event y w then (1:ℝ) else 0) = single (w z) := by
        simp [event,single,invalidMask,positive_run,negativeMask,extend,hC hy,z,not_le,not_lt]
      simp_rw [he]
      rw [marginal]
      exact a.column_mask_bound h bits i R hr rev q y s k hw
    _ = _ := by simp

theorem masked_failure (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (rev : Bool) (t s k : ℕ) (hw : 0 < a.width) (hst : s ≤ t)
    (hn : a.edges.length ≤ n*a.width) (C : Finset ℕ) (hC : a.columns R rev ⊆ C)
    (d : Tape k (Fin a.width)) {N : ℕ} (v : Tape N P) :
    let K := (2*n) ⌈/⌉ (t+1)
    average (fun w : C → Tape k (Fin a.width) =>
      if (run h bits (a.masked R P hr rev (2*t) s K (extend C w d) v) i).value.isNone
      then (1:ℝ) else 0) ≤ (a.columns R rev).card * Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80) := by
  let W := a.allBad h R hr rev (2*t)
  let p := a.layout R hr rev (2*t)
  apply (average_mono _ _ ?_).trans (a.masks_failure h bits i R hr rev (2*t) s k hw C hC d)
  intro w
  let mt := extend C w d
  let neg := negativeMask h (a.columnSlot R hr rev (2*t)) s mt
  let I := observed P v ∩ p.eligible h R P neg
  by_cases he : ∃ y ∈ a.columns R rev, invalidMask (badDegree W (a.code (!rev)) y) s (neg y)
  · rw [if_pos he]; split <;> norm_num
  · have hneg (y : ℕ) (hy : neg y = true) : badDegree W (a.code (!rev)) y ≤ t := by
      by_cases hyC : y ∈ a.columns R rev
      · have hn' : ¬s < badDegree W (a.code (!rev)) y :=
          fun hgt => he ⟨y,hyC,Or.inr ⟨hy,hgt⟩⟩
        omega
      · have hF : W.filter (a.code (!rev) · = y) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro j hj hbad
          exact hyC (hbad ▸ mem_image_of_mem _ (a.eligible_subset h R _ hr rev (2*t) _ hj))
        simp [badDegree,hF]
    have hsafe : ((p.truth h).selected I).card ≤ (2*n) ⌈/⌉ (t+1) := a.safe_cap h R P I hr rev t neg hw hn inter_subset_right hneg
    rw [if_neg he,(a.masked_run h bits i R P hr rev (2*t) s _ _ v).1,p.search_value]
    change (if (if ((p.truth h).selected I).card ≤ (2*n) ⌈/⌉ (t+1) then some _ else none).isNone then (1:ℝ) else 0) ≤ 0
    simp only [if_pos hsafe,Option.isNone_some,Bool.false_eq_true,if_false,le_refl]

end OptimalSorting.Incidences.Array
