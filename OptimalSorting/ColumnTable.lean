import OptimalSorting.ColumnTableMachine
import OptimalSorting.SeedScreen

namespace OptimalSorting.ColumnTableMachine
open Model Incidences Finset GeneralizedSorting.Machine CellScanMachine PhysicalCellMachine
variable {n : ℕ} {G : Graph n}

theorem original_offsets (a : Incidences.Array G) (rev : Bool) (y : ℕ) :
    (List.range a.edges.length).filter (fun j => decide (a.code (!rev) j=y)) = a.column rev y := by
  let xs := (List.range a.edges.length).filter (fun j => decide (a.code (!rev) j=y))
  have hset : xs.toFinset = a.allSlots.filter (a.code (!rev) · = y) := by ext j; simp [xs,Array.allSlots]
  have hd : xs.Nodup := List.nodup_range.filter _
  have ho : xs.Sorted (· ≤ ·) := (List.sorted_le_range _).filter _
  exact ((List.toFinset_sort (· ≤ ·) hd).mpr ho).symm.trans (congrArg (Finset.sort (· ≤ ·)) hset)

def columnValues (a : Incidences.Array G) (R : Finset ℕ) (rev : Bool) (y : ℕ) (value : ℕ → Data) :=
  (a.column rev y).map fun j => entry (decide (j∈R)) (value j)

def budget (n m : ℕ) := m*(7*(n+m+1)^2+43)+9

theorem column_exec (a : Incidences.Array G) (R : Finset ℕ) (rev : Bool) (y : ℕ) (value : ℕ → Data) (s : Store 14)
    (h6 : s 6 = SplitMachine.table a (!rev)) (h8 : s 8 = liveMask a R)
    (h9 : s 9 = listData value (List.range a.edges.length)) (h10 : s 10 = Data.unary y) :
    ∃ t c, Exec code s t c ∧ c ≤ budget n a.edges.length ∧ t 13 = Data.list (columnValues a R rev y value) := by
  obtain ⟨t,c,ht,hc,ho⟩ := code_exec (a.code (!rev)) (fun j => decide (j∈R)) value y
    ((n+a.edges.length+1)^2) (List.range a.edges.length)
    (fun j hj => SplitMachine.identifier_bound a (!rev) (List.mem_range.mp hj)) s h6 h8 h9 h10
  exact ⟨t,c,ht,by simpa [budget] using hc,by simpa only [columnValues, values,original_offsets] using ho⟩

theorem physical_offset (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool) (q y : ℕ)
    (z : Fin a.width) :
    (columnValues a R rev y (atSlot a))[z.val]?.getD .nil =
      optionData ((a.columnSlot R hr rev q y z).map arcValue) := by
  cases hj : (a.column rev y)[z.val]? with
  | none => simp [columnValues,Array.columnSlot,hj,optionData]
  | some j =>
    by_cases hR : j∈R
    · have hj' := mem_range.mp (hr hR)
      simp [columnValues,Array.columnSlot,hj,SearchProgram.Layout.slot,Array.layout,a.physical_at R hr rev hR,
        hR,atSlot,List.getElem?_eq_getElem hj',entry,optionData,arcValue,Array.arc]
    · simp [columnValues,Array.columnSlot,hj,SearchProgram.Layout.slot,hR,entry,optionData]

theorem mark_offset (a : Incidences.Array G) (R : Finset ℕ) (y : ℕ) (z : Fin a.width) :
    (columnValues a R false y (fun j => Data.unary (a.code false j)))[z.val]?.getD .nil =
      Data.optionUnary (a.markAt R y z) := by
  cases hj : (a.column false y)[z.val]? with
  | none => simp [columnValues,Array.markAt,hj,Data.optionUnary]
  | some j => by_cases hR : j∈R <;> simp [columnValues,Array.markAt,hj,hR,entry,Data.optionUnary]

end OptimalSorting.ColumnTableMachine
