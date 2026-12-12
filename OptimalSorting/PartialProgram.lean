import OptimalSorting.CoarseArray
import OptimalSorting.Sequential
import OptimalSorting.CallBounds

namespace OptimalSorting.Partial
open Finset Model Incidences Incidences.Array FiniteProgram PairParameters SampleCount Coarse
variable {n : ℕ} {G : Graph n}

local instance (priority := high) : BEq (Edge G) := instBEqOfDecidableEq

def edgeEnum (F : Finset (Edge G)) : Fin (edgeList F).length ≃ F where
  toFun j := ⟨(edgeList F)[j.val],edgeList_set F ▸ List.mem_toFinset.mpr (List.getElem_mem ..)⟩
  invFun e := ⟨(edgeList F).idxOf e.val,List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp ((edgeList_set F).symm ▸ e.property))⟩
  left_inv j := Fin.ext (List.idxOf_getElem (edgeList_nodup F) _ _)
  right_inv e := Subtype.ext (List.getElem_idxOf ..)

def edgeDraw (F : Finset (Edge G)) (hF : F.Nonempty) : FiniteProgram G F :=
  (slot (edgeList F).length (by rw [edgeList_length]; exact hF.card_pos)).map (edgeEnum F)

theorem edgeDraw_uniform (F : Finset (Edge G)) (hF : F.Nonempty) : Uniform (edgeDraw F hF) :=
  uniform_equiv (uniform_slot _ _) (edgeEnum F)

def coarseDraw (F : Finset (Edge G)) (hF : F.Nonempty) (r : ℕ) : FiniteProgram G (List (Vertex n)) :=
  onDraw ((edgeDraw F hF).vector (sampleSize r n)) (coarse G F)

theorem coarseDraw_cost (h : Hidden G) (F : Finset (Edge G)) (hF : F.Nonempty) (r : ℕ) :
    cost h (coarseDraw F hF r) = sampleSize r n := by
  letI := hF.to_subtype
  unfold cost coarseDraw
  rw [eval_onDraw (uniform_vector (edgeDraw_uniform F hF) _)]
  simp only [coarse_queries,one_mul,add_zero,average_const]

theorem coarseDraw_mistakes {n : ℕ} (G : Graph (n+1)) (h : Hidden G) (F : Finset (Edge G)) (hF : F.Nonempty)
    (D q r : ℕ) (hr : 0 < r) :
    mean h (coarseDraw F hF r) (fun xs =>
      let a := predictArray F (orderPredict xs) D
      ((a.allBad h a.allSlots (Subset.refl _) false q).card:ℝ)) ≤
      (1/(r:ℝ)+(2*r:ℝ)/2^(n+1))*F.card := by
  letI := hF.to_subtype
  unfold mean coarseDraw
  rw [eval_onDraw (uniform_vector (edgeDraw_uniform F hF) _)]
  simp only [zero_mul,zero_add]
  exact coarse_initial_mean G F hF h (fun _ => false) 0 D q r hr

def rateExponent : ℕ → ℕ
  | 0 => 49
  | 1 => 25
  | _ => 13

def ordinaryStages (a : Incidences.Array G) (hw : 0 < a.width) (hn : 0 < n) : Stage G a.allSlots :=
  fun j U =>
    let t := a.width/ordinaryDivisor
    let K := (2*n) ⌈/⌉ (t+1)
    let P := padding n a.width
    let hp : P.Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
    a.ordinaryCall U.val P U.property hp t K (maskDraws n a.width t)
      (trials n (denominator a.width (rateExponent j))) flagDraws hw

structure Prediction (G : Graph n) where
  pending : Finset (Edge G)
  direction : Edge G → Bool

def finish (a : Incidences.Array G) (v : Option (Restricted a.allSlots)) : Prediction G :=
  ⟨a.physicalSet (deferred a.allSlots (v.map Subtype.val)),a.predict⟩

def fromCoarse (F : Finset (Edge G)) (D : ℕ) (hw : 0 < D) (hn : 0 < n) (xs : List (Vertex n)) :
    FiniteProgram G (Prediction G) :=
  let a := predictArray F (orderPredict xs) D
  (runStages a.allSlots (ordinaryStages a hw hn) 3).map (finish a)

/-- The Section 6 program keeps one prediction and split across all three pairs.
On every cap failure it defers its whole original input. All rates are integers. -/
def predictor (F : Finset (Edge G)) (r : ℕ) : FiniteProgram G (Prediction G) :=
  if hF : F.Nonempty then
    if hn : 0 < n then
      let D := F.card ⌈/⌉ n
      if hw : 0 < D then (coarseDraw F hF r).bind (fromCoarse F D hw hn)
      else .done ⟨F,fun _ => false⟩
    else .done ⟨F,fun _ => false⟩
  else .done ⟨F,fun _ => false⟩

theorem finish_subset (F : Finset (Edge G)) (predict : Edge G → Bool) (D : ℕ)
    (v : Option (Restricted (predictArray F predict D).allSlots)) :
    (finish (predictArray F predict D) v).pending ⊆ F := by
  exact (filter_subset ..).trans (edgeList_set F).le

theorem finish_failure (F : Finset (Edge G)) (predict : Edge G → Bool) (D : ℕ) :
    (finish (predictArray F predict D) none).pending = F := by
  ext e
  simp only [finish,Option.map_none,deferred,Array.physicalSet,Array.allSlots,mem_filter,mem_range,
    List.mem_toFinset,List.idxOf_lt_length_iff,and_self,predictArray]
  rw [← List.mem_toFinset,edgeList_set]

theorem finished_volume (a : Incidences.Array G) (v : Option (Restricted a.allSlots)) :
    (finish a v).pending.card = (deferred a.allSlots (v.map Subtype.val)).card := by
  apply a.physicalSet_card
  cases v with
  | none => exact Subset.refl _
  | some U => exact sdiff_subset

end OptimalSorting.Partial
