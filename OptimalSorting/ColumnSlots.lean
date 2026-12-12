import OptimalSorting.PhysicalCosts
import OptimalSorting.LazyMask

namespace OptimalSorting.Incidences.Array
open Finset Model SearchProgram Layout Mask SampleCount CrossCost
variable {n : ℕ} {G : Graph n} (a : Array G)

/-- The padded list uses its original offsets on both successive remainders. -/
def column (rev : Bool) (y : ℕ) := (a.allSlots.filter (a.code (!rev) · = y)).sort (· ≤ ·)

theorem column_size (rev : Bool) (y : ℕ) (hw : 0 < a.width) :
    (a.column rev y).length ≤ a.width := by
  simpa [column,code] using DegreeSplit.degree_le a.allSlots a.allSlots (Subset.refl _)
    (a.vertex (!rev)) hw y

def columnSlot (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool) (q y : ℕ) : Slots G (Fin a.width) :=
  fun z => (a.column rev y)[z.val]?.bind fun j => (a.layout R hr rev q).slot R j

theorem bad_at (h : Hidden G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool) (q : ℕ) (j : ℕ) :
    bad h ((a.layout R hr rev q).slot R) j = true ↔
      j ∈ (a.layout R hr rev q).eligible h R a.allSlots (fun _ => true) := by
  rw [a.eligible_at]
  by_cases hj : j ∈ R
  · simp [bad,Layout.slot,hj,layout,a.physical_at R hr rev hj,hr hj]
  · simp [bad,Layout.slot,hj]

theorem column_degree (h : Hidden G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool) (q y : ℕ)
    (hw : 0 < a.width) :
    let E := (a.layout R hr rev q).eligible h R a.allSlots (fun _ => true)
    (badSet h (a.columnSlot R hr rev q y)).card = badDegree E (a.code (!rev)) y := by
  let p := a.layout R hr rev q
  let E := p.eligible h R a.allSlots (fun _ => true)
  let col := a.column rev y
  let B := badSet h (a.columnSlot R hr rev q y)
  let F := E.filter (a.code (!rev) · = y)
  have hlen : col.length ≤ a.width := a.column_size rev y hw
  have hbad (z : Fin a.width) : z ∈ B ↔ ∃ j, col[z.val]? = some j ∧ j ∈ E := by
    cases he : col[z.val]? with
    | none => simp [B,badSet,bad,columnSlot,← show col = a.column rev y from rfl,he]
    | some j =>
      simp only [B,badSet,mem_filter,mem_univ,true_and,Option.some.injEq,exists_eq_left']
      simpa only [bad,columnSlot,← show col = a.column rev y from rfl,he,Option.bind_some] using a.bad_at h R hr rev q j
  have hjcol {j : ℕ} (hj : j ∈ F) : j ∈ col := by
    obtain ⟨he,hy⟩ := mem_filter.mp hj
    exact (mem_sort _).mpr (mem_filter.mpr ⟨(mem_filter.mp he).1,hy⟩)
  let embed := fun j (hj : j ∈ F) => (⟨col.idxOf j,
    (List.idxOf_lt_length_iff.mpr (hjcol hj)).trans_le hlen⟩ : Fin a.width)
  have hget (j : ℕ) (hj : j ∈ F) : col[(embed j hj).val]? = some j := by
    exact List.getElem?_idxOf (hjcol hj)
  change B.card = F.card
  symm
  apply card_bij embed
  · intro j hj; exact (hbad _).mpr ⟨j,hget j hj,(mem_filter.mp hj).1⟩
  · intro j hj k hk he
    exact (List.idxOf_inj (hjcol hj) (hjcol hk)).mp (congrArg Fin.val he)
  · intro z hz
    obtain ⟨j,hg,hj⟩ := (hbad z).mp hz
    have hmem := List.mem_of_getElem? hg
    have hF : j ∈ F := mem_filter.mpr ⟨hj,(mem_filter.mp ((mem_sort _).mp hmem)).2⟩
    refine ⟨j,hF,Fin.ext ?_⟩
    obtain ⟨hh,rfl⟩ := List.getElem?_eq_some_iff.mp hg
    exact List.idxOf_getElem (Finset.sort_nodup ..) _ hh

/-- Accuracy of a lazily sampled physical column in either direction. -/
theorem column_mask_bound (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) (R : Finset ℕ)
    (hr : R ⊆ a.allSlots) (rev : Bool) (q y t k : ℕ) (hw : 0 < a.width) :
    let E := (a.layout R hr rev q).eligible h R a.allSlots (fun _ => true)
    let b := badDegree E (a.code (!rev)) y
    average (fun w : Tape k (Fin a.width) =>
      let pos := (run h tape (positive (a.columnSlot R hr rev q y) t w) i).value
      if (pos = true ∧ 2*b < t) ∨ (pos = false ∧ t < b) then (1:ℝ) else 0) ≤
      Real.exp (-(k:ℝ)*(t/(a.width:ℝ))/80) := by
  have hb := inaccurate_probability h tape i hw (a.columnSlot R hr rev q y) t k
  dsimp only at hb
  rw [a.column_degree h R hr rev q y hw] at hb
  exact hb

end OptimalSorting.Incidences.Array
