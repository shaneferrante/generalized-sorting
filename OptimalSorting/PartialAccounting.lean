import OptimalSorting.PartialProgram

namespace OptimalSorting.FiniteProgram
open Finset Model Incidences.Array
variable {n : ℕ} {G : Graph n}

def heldSize (R : Finset ℕ) (v : Option (Restricted R)) : ℝ := (deferred R (v.map Subtype.val)).card

/-- All earlier deferrals remain held. A final failed stage adds every edge of
its entry set, which makes the original input the final held set. -/
theorem heldSize_restrict (R : Finset ℕ) (U : Restricted R) (v : Option (Finset ℕ)) :
    heldSize R (restrictOutput U v) = heldSize R (some U) + (deferred U.val v).card := by
  cases v with
  | none =>
    change (R.card:ℝ) = ((R \ U.val).card:ℝ)+U.val.card
    exact_mod_cast (card_sdiff_add_card_eq_card U.property).symm
  | some V =>
    change ((R \ (V ∩ U.val)).card:ℝ) = ((R \ U.val).card:ℝ)+(U.val \ V).card
    have he : R \ (V ∩ U.val) = (R \ U.val) ∪ (U.val \ V) := by
      ext j; simp only [mem_sdiff,mem_inter,mem_union]; have hh : j ∈ U.val → j ∈ R := fun hj => U.property hj; tauto
    have hd : Disjoint (R \ U.val) (U.val \ V) := disjoint_left.mpr
      (fun j hj hv => (mem_sdiff.mp hj).2 (mem_sdiff.mp hv).1)
    rw [he,card_union_of_disjoint hd,Nat.cast_add]

theorem prefix_held (h : Hidden G) (R : Finset ℕ) (step : Stage G R) (j : ℕ)
    (b : ℝ) (hb : 0 ≤ b)
    (hs : ∀ U, mean h (step j U) (fun v => ((deferred U.val v).card:ℝ)) ≤ b) :
    mean h (runStages R step (j+1)) (heldSize R) ≤ mean h (runStages R step j) (heldSize R) + b := by
  let p := runStages R step j
  have hlocal (x : Option (Restricted R)) : mean h (advance step j x) (heldSize R) ≤ heldSize R x+b := by
    cases x with
    | none => exact le_add_of_nonneg_right hb
    | some U =>
      rw [advance,mean_map]
      simp_rw [heldSize_restrict]
      rw [mean_add,mean_const]
      exact add_le_add_left (hs U) _
  have hh := eval_mono h 0 _ _ hlocal p
  change mean h p _ ≤ mean h p _ at hh
  rw [mean_add,mean_const] at hh
  rw [runStages,mean_bind]
  exact hh

theorem stages_held (h : Hidden G) (R : Finset ℕ) (step : Stage G R) (k : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hs : ∀ j < k, ∀ U, mean h (step j U) (fun v => ((deferred U.val v).card:ℝ)) ≤ b) :
    mean h (runStages R step k) (heldSize R) ≤ k*b := by
  induction k with
  | zero => simp [runStages,mean,eval,heldSize,deferred]
  | succ k ih =>
    have hh := prefix_held h R step k b hb (hs k (Nat.lt_succ_self _))
    have hh' := ih (fun j hj => hs j (Nat.lt_succ_of_lt hj))
    push_cast; linarith

end OptimalSorting.FiniteProgram

namespace OptimalSorting.Partial
open Finset Model Incidences Incidences.Array FiniteProgram
variable {n : ℕ} {G : Graph n}

/-- Count wrong committed physical predictions exactly on each successful or
failed result of the three stages. -/
def mistakes (h : Hidden G) (F : Finset (Edge G)) (r : Prediction G) :=
  ((F \ r.pending).filter (fun e => h.answer e ≠ r.direction e)).card

theorem finished_errors (F : Finset (Edge G)) (pred : Edge G → Bool) (D : ℕ) (h : Hidden G) (q : ℕ)
    (v : Option (Restricted (predictArray F pred D).allSlots)) :
    let a := predictArray F pred D
    ((mistakes h F (finish a v)):ℝ) = errors (a.allBad h a.allSlots (Subset.refl _) false q) v := by
  let a := predictArray F pred D
  let W := a.allBad h a.allSlots (Subset.refl _) false q
  cases v with
  | none =>
    simp [mistakes,finish_failure,errors,loss]
  | some U =>
    have hset : F \ (finish a (some U)).pending = a.physicalSet U.val := by
      ext e; change e ∈ F \ a.physicalSet (a.allSlots \ U.val) ↔ e ∈ a.physicalSet U.val
      have he : e ∈ F ↔ e ∈ a.edges.toFinset := (edgeList_set F).symm ▸ Iff.rfl
      simp only [mem_sdiff,Array.physicalSet,mem_filter,← he,Array.allSlots,mem_range,List.idxOf_lt_length_iff]
      have hh : e ∈ a.edges ↔ e ∈ F := by rw [he,List.mem_toFinset]
      tauto
    have hE := a.physical_mistakes h U.val U.property false q
    have hw := a.allBad_restrict h a.allSlots U.val (Subset.refl _) U.property false false q
    have hc := a.physicalSet_card (a.allBad h U.val U.property false q) (a.eligible_subset h _ _ _ _ _ _ |>.trans U.property)
    change ((((F \ (finish a (some U)).pending).filter (fun e => h.answer e ≠ a.predict e)).card:ℝ)) =
      ((W ∩ U.val).card:ℝ)
    rw [hset,← hE,hc,hw,inter_comm]

end OptimalSorting.Partial
