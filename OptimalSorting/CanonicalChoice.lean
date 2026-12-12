import OptimalSorting.SearchPrecedence

namespace OptimalSorting.CanonicalChoice
open Model Finset GeneralizedSorting GeneralizedSorting.Machine SearchProgram.Layout SearchPrecedence
variable {n : ℕ} {G : Graph n}

def first (S : Finset ℕ) : Option ℕ := if hs : S.Nonempty then some (S.min' hs) else none
def activeColumns (M : ℕ) (p : SearchProgram.Layout G) (A T : Finset ℕ) : Finset (Fin M) :=
  univ.filter fun j => p.active A T j.val

theorem eligible_iff (M : ℕ) (p : SearchProgram.Layout G) (I S A T : Finset ℕ) (known : ℕ → Finset ℕ)
    (bound : I.image p.col ⊆ range M) (y : Fin M) :
    y.val ∈ p.choices known I S A T ↔
      y ∈ restrict M (S \ A) ∧ ∀ x ∈ activeColumns M p A T, (x,y) ∉ edges M p I known := by
  simp only [choices,mem_filter,SearchPrecedence.restrict,mem_univ,true_and,activeColumns,edges,predecessors,mem_image,not_exists,not_and]
  constructor
  · rintro ⟨hy,h⟩
    exact ⟨hy,fun x hx j hj he => h j hj.1 hj.2 (he ▸ hx)⟩
  · rintro ⟨hy,h⟩
    exact ⟨hy,fun j hj hrow ha => h ⟨p.col j,mem_range.mp (bound (mem_image_of_mem _ hj))⟩ ha j ⟨hj,hrow⟩ rfl⟩

theorem find_first (M : ℕ) (S : Finset ℕ) (bound : S⊆range M) :
    ((List.finRange M).find? (fun y => decide (y.val∈S))).map Fin.val = first S := by
  by_cases hs : S.Nonempty
  · let m := S.min' hs
    let f : Fin M := ⟨m,mem_range.mp (bound (min'_mem S hs))⟩
    have hf : (List.finRange M).find? (fun y => decide (y.val∈S)) = some f := by
      apply List.find?_eq_some_iff_getElem.mpr
      refine ⟨decide_eq_true (min'_mem S hs),m,by simpa [f] using f.isLt,by simp [f],?_⟩
      intro j hj
      have hm : j∉S := fun h => (Nat.not_le_of_gt hj) (min'_le S j h)
      simpa using hm
    simp [hf,first,hs,m,f]
  · have hf : (List.finRange M).find? (fun y => decide (y.val∈S)) = none := by
      apply List.find?_eq_none.mpr
      intro y _; simpa using (fun hy => hs ⟨y.val,hy⟩ : y.val∉S)
    simp [hf,first,hs]

theorem source_scan (M : ℕ) (p : SearchProgram.Layout G) (I S A T : Finset ℕ) (known : ℕ → Finset ℕ)
    (hI : I.image p.col ⊆ range M) (hS : S ⊆ range M) :
    sourceScan (remainingBits (activeColumns M p A T)) (directedColumns (edges M p I known)) (remainingBits (restrict M (S \ A))) 0 =
      first (p.choices known I S A T) := by
  let E := edges M p I known
  let active := activeColumns M p A T
  let remaining := restrict M (S \ A)
  have hh := sourceScan_maps (List.finRange M) (remainingBits active) (columnBits E) (fun y => decide (y∈remaining))
    Fin.val 0 (by simp [List.map_coe_finRange,List.range'_eq_map_range])
  have he : (fun y => decide (y∈remaining) && noOverlap (remainingBits active) (columnBits E y)) =
      (fun y : Fin M => decide (y.val∈p.choices known I S A T)) := by
    funext y; apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,noOverlap_column]
    exact (eligible_iff M p I S A T known hI y).symm
  rw [he] at hh
  exact hh.trans (find_first M _ ((filter_subset ..).trans (sdiff_subset.trans hS)))

end OptimalSorting.CanonicalChoice
