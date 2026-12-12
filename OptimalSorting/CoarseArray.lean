import OptimalSorting.CoarseProgram
import OptimalSorting.PairRates

namespace OptimalSorting.Incidences
open Finset Model SampleCount Coarse CrossCost
variable {n : ℕ} {G : Graph n}

/-- Enumerate a subset by scanning the public input list, so the array order
depends only on the graph and the set of pending edges. -/
def edgeList (F : Finset (Edge G)) := G.edges.attach.filter (· ∈ F)

theorem edgeList_nodup (F : Finset (Edge G)) : (edgeList F).Nodup := G.nodup.attach.filter _

theorem edgeList_set (F : Finset (Edge G)) : (edgeList F).toFinset = F := by ext e; simp [edgeList]

theorem edgeList_length (F : Finset (Edge G)) : (edgeList F).length = F.card := by
  rw [← List.toFinset_card_of_nodup (edgeList_nodup F),edgeList_set]

def predictArray (F : Finset (Edge G)) (predict : Edge G → Bool) (D : ℕ) : Array G :=
  ⟨edgeList F,edgeList_nodup F,predict,D⟩

def orderPredict (xs : List (Vertex n)) (e : Edge G) := decide (xs.idxOf e.val.1 < xs.idxOf e.val.2)

theorem wrong_orderPrediction (h : Hidden G) (xs : List (Vertex n)) (hx : xs.toFinset = univ) (e : Edge G) :
    h.answer e ≠ orderPredict xs e ↔ xs.idxOf (truth h e).2 < xs.idxOf (truth h e).1 := by
  have hmem (u : Vertex n) : u ∈ xs := List.mem_toFinset.mp (hx ▸ mem_univ _)
  have hne : xs.idxOf e.val.1 ≠ xs.idxOf e.val.2 := fun he =>
    (G.canonical _ e.property).ne ((List.idxOf_inj (hmem _) (hmem _)).mp he)
  cases ha : h.answer e <;> simp [truth,oriented,ha,orderPredict]; omega

local instance (priority := high) : BEq (Edge G) := instBEqOfDecidableEq

namespace Array
variable (a : Array G)

/-- Convert an incidence subgraph back to physical allowed edges. -/
def physicalSet (U : Finset ℕ) := a.edges.toFinset.filter fun e => a.edges.idxOf e ∈ U

theorem physicalSet_card (U : Finset ℕ) (hu : U ⊆ a.allSlots) : (a.physicalSet U).card = U.card := by
  let S := a.physicalSet U
  apply card_bij (fun e (_ : e ∈ S) => a.edges.idxOf e)
  · exact fun e he => (mem_filter.mp he).2
  · intro e he f hf hij
    exact (List.idxOf_inj (List.mem_toFinset.mp (mem_filter.mp he).1) (List.mem_toFinset.mp (mem_filter.mp hf).1)).mp hij
  · intro j hj
    have hlen := mem_range.mp (hu hj)
    have hi := List.idxOf_getElem a.nodup j hlen
    exact ⟨a.edges[j],mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem ..),hi ▸ hj⟩,hi⟩

theorem physical_mistakes (h : Hidden G) (U : Finset ℕ) (hu : U ⊆ a.allSlots) (rev : Bool) (q : ℕ) :
    a.physicalSet (a.allBad h U hu rev q) = (a.physicalSet U).filter (fun e => h.answer e ≠ a.predict e) := by
  ext e
  by_cases he : e ∈ a.edges
  · have hi := List.idxOf_lt_length_iff.mpr he
    have hget := List.getElem_idxOf (l := a.edges) hi
    simp only [physicalSet,mem_filter,List.mem_toFinset,he,true_and,allBad,a.eligible_at,allSlots,
      mem_range,hi,hget,and_true,exists_prop]
  · simp [physicalSet,he]

end Array

theorem initial_errors (F : Finset (Edge G)) (h : Hidden G) (xs : List (Vertex n)) (hx : xs.toFinset = univ)
    (D q : ℕ) :
    let a := predictArray F (orderPredict xs) D
    (a.allBad h a.allSlots (Subset.refl _) false q).card = (disagreement h F xs).card := by
  let a := predictArray F (orderPredict xs) D
  let W := a.allBad h a.allSlots (Subset.refl _) false q
  have hW : W ⊆ a.allSlots := a.eligible_subset h _ _ _ _ _ _
  have hF : a.physicalSet a.allSlots = F := by
    ext e
    simp only [Array.physicalSet,mem_filter,List.mem_toFinset,Array.allSlots,mem_range,List.idxOf_lt_length_iff,and_self]
    change e ∈ edgeList F ↔ e ∈ F
    rw [← List.mem_toFinset,edgeList_set]
  have heq : (disagreement h F xs).image Subtype.val = a.physicalSet W := by
    rw [a.physical_mistakes h a.allSlots (Subset.refl _) false q,hF]
    ext e
    simp only [mem_image,disagreement,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨v,hv,rfl⟩; exact ⟨v.property,(wrong_orderPrediction h xs hx _).mpr hv⟩
    · rintro ⟨he,hw⟩; exact ⟨⟨e,he⟩,(wrong_orderPrediction h xs hx _).mp hw,rfl⟩
  exact (a.physicalSet_card W hW).symm.trans ((congrArg card heq.symm).trans (card_image_of_injective _ Subtype.val_injective))

/-- Equation (9) bounds the actual number of physical incidence mistakes
entering every reached ordinary pair on a restriction of the coarse prediction. -/
theorem coarse_initial_mean {n : ℕ} (G : Graph (n+1)) (F : Finset (Edge G)) (hF : F.Nonempty)
    (h : Hidden G) (bits : ℕ → Bool) (i D q r : ℕ) (hr : 0 < r) :
    average (fun w : Tape (sampleSize r (n+1)) F =>
      let xs := (run h bits (coarse G F w) i).value
      let a := predictArray F (orderPredict xs) D
      ((a.allBad h a.allSlots (Subset.refl _) false q).card:ℝ)) ≤
      (1/(r:ℝ)+(2*r:ℝ)/2^(n+1))*F.card := by
  letI : Nonempty F := hF.to_subtype
  let xs := fun w : Tape (sampleSize r (n+1)) F => (run h bits (coarse G F w) i).value
  let W := fun w => disagreement h F (xs w)
  let bad := fun w => if 1/(r:ℝ) ≤ mass (W w) then (1:ℝ) else 0
  have hf : (0:ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hlocal (w) :
      let a := predictArray F (orderPredict (xs w)) D
      ((a.allBad h a.allSlots (Subset.refl _) false q).card:ℝ) ≤ (1/(r:ℝ))*F.card + F.card*bad w := by
    have hx : (xs w).toFinset = univ := by
      simpa [xs,coarse,run_queryList] using
        (topSort_extension (trueArcs h (training w)) h.rank (trueArcs_valid h _) (n+1) univ (by simp)).1
    dsimp only; rw [initial_errors F h (xs w) hx D q]
    have hu : (W w).card ≤ F.card := (card_le_card (filter_subset ..)).trans_eq (by simp)
    change ((W w).card:ℝ) ≤ _
    by_cases hi : 1/(r:ℝ) ≤ mass (W w)
    · simp only [bad,if_pos hi,mul_one]; exact (show ((W w).card:ℝ) ≤ F.card by exact_mod_cast hu).trans
        (le_add_of_nonneg_left (by positivity))
    · have hh := le_of_lt (lt_of_not_ge hi)
      change ((W w).card:ℝ)/(Fintype.card F:ℝ) ≤ _ at hh
      rw [Fintype.card_coe] at hh
      simpa only [bad,if_neg hi,mul_zero,add_zero] using (div_le_iff₀ hf).mp hh
  have hh := average_mono _ _ hlocal
  rw [average_add,average_const,average_mul] at hh
  have hbad : average bad ≤ (2*r:ℝ)/2^(n+1) := coarse_failure G F hF h r hr bits i
  exact hh.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hbad hf.le) _).trans_eq (by ring))

end OptimalSorting.Incidences
