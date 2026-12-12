import OptimalSorting.Incidences
import Mathlib.Order.Interval.Finset.Fin

namespace OptimalSorting.DegreeSplit
open Finset

/-- Ranking an incidence within its sorted endpoint fiber can be implemented by
counting equal endpoint labels strictly before its public incidence index. -/
theorem position_prefix (v : ℕ → ℕ) {i m : ℕ} (hi : i<m) :
    position (range m) v i = ((range i).filter (fun j => v j=v i)).card := by
  let S := fiber (range m) v (v i)
  have him : i ∈ S := mem_filter.mpr ⟨mem_range.mpr hi,rfl⟩
  let e := S.orderIsoOfFin rfl
  let a := e.symm ⟨i,him⟩
  have ha : e a = ⟨i,him⟩ := e.apply_symm_apply _
  calc
    _ = a.val := (orderIsoOfFin_symm_apply S rfl ⟨i,him⟩).symm
    _ = (Iio a).card := by simp
    _ = _ := by
      apply card_bij (fun j _ => (e j).val)
      · intro j hj
        have hji := e.strictMono (mem_Iio.mp hj)
        rw [ha] at hji
        exact mem_filter.mpr ⟨mem_range.mpr hji,(mem_filter.mp (e j).property).2⟩
      · intro j _ k _ h; exact e.injective (Subtype.ext h)
      · intro j hj
        obtain ⟨hj,hv⟩ := mem_filter.mp hj
        have hj' := mem_range.mp hj
        let w : S := ⟨j,mem_filter.mpr ⟨mem_range.mpr (hj'.trans hi),hv⟩⟩
        exact ⟨e.symm w,mem_Iio.mpr (e.symm.strictMono (show w < ⟨i,him⟩ from hj')),Subtype.ext_iff.mp (e.apply_symm_apply w)⟩

theorem prefix_count (v : ℕ → ℕ) (u i : ℕ) :
    ((List.range i).map v).count u = ((range i).filter (fun j => v j=u)).card := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.count_append,range_add_one,filter_insert]
    by_cases h : v i=u <;> simp [h,ih]

theorem position_list (v : ℕ → ℕ) {i m : ℕ} (hi : i<m) :
    position (range m) v i = (((List.range m).map v).take i).count (v i) := by
  rw [position_prefix v hi,← prefix_count,← List.map_take,List.take_range,min_eq_left hi.le]

end OptimalSorting.DegreeSplit
