import OptimalSorting.PrecedenceMatrixMachine

namespace OptimalSorting.PrecedenceMatrixMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine
open CellScanMachine SparseMark WitnessFilterMachine SearchProgram.Layout SearchPrecedence
variable {n : ℕ} {G : Graph n}

theorem cells_length (a : Incidences.Array G) (I : Finset ℕ) (rev : Bool) (M : ℕ) (T : ℕ → Finset ℕ) (bs : List Bool) (start : ℕ) :
    (cells a I rev M T bs start).length = bs.length := by
  induction bs generalizing start <;> simp_all [cells]

theorem cells_get (a : Incidences.Array G) (I : Finset ℕ) (rev : Bool) (M : ℕ) (T : ℕ → Finset ℕ)
    (bs : List Bool) (start j : ℕ) (hj : j<bs.length) :
    (cells a I rev M T bs start)[j]'(by rwa [cells_length]) =
      if bs[j] then bitmap (WitnessIndexMask.bits M (PredecessorColumnMachine.parents a rev (T (start+j)) I)) else Data.unary M := by
  induction bs generalizing start j with
  | nil => contradiction
  | cons b bs ih =>
    cases j with
    | zero => simp [cells]
    | succ j => simpa [cells,Nat.add_left_comm,Nat.add_comm,Nat.add_assoc] using ih (start+1) j (by simpa using hj)

theorem remaining_bits (M : ℕ) (Y : Finset ℕ) : remainingBits (restrict M Y) = WitnessIndexMask.bits M Y := by
  apply List.ext_getElem <;> simp [remainingBits,SearchPrecedence.restrict,WitnessIndexMask.bits]

theorem col_bits (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota M : ℕ)
    (T : ℕ → Finset ℕ) (y : Fin M) : columnBits (edges M (a.layout R hr rev quota) I T) y =
      WitnessIndexMask.bits M (PredecessorColumnMachine.parents a rev (T y.val) I) := by
  apply List.ext_getElem <;> simp [columnBits,edges,WitnessIndexMask.bits,predecessors,PredecessorColumnMachine.parents,Array.layout]

theorem matrix_data (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota : ℕ)
    (Y : Finset ℕ) (bs : List Bool) (T : ℕ → Finset ℕ) (rep : Represents bs Y) (off : ∀ y∉Y, T y = ∅) :
    Data.list (cells a I rev bs.length T bs 0) = columnsData (directedColumns (edges bs.length (a.layout R hr rev quota) I T)) := by
  unfold columnsData directedColumns
  congr 1
  apply List.ext_getElem
  · simp [cells_length]
  · intro j hj _
    have hlt : j<bs.length := by rwa [cells_length] at hj
    rw [cells_get a I rev bs.length T bs 0 j hlt]
    simp only [List.getElem_map,List.getElem_finRange,Nat.zero_add,col_bits]
    cases hv : bs[j] with
    | true => rfl
    | false =>
      have hn : j∉Y := by simpa [atIndex,List.getElem?_eq_getElem hlt,hv] using (rep j).symm
      simp [off j hn,PredecessorColumnMachine.parents]
      exact (WitnessIndexMask.blank _).symm

def known (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota : ℕ) (h : Hidden G) :=
  CrossTableMachine.learned (a.layout R hr rev quota) I h

theorem groups_eq (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota : ℕ) (h : Hidden G)
    (bs : List Bool) (rep : Represents bs (I.image (a.code (!rev)))) :
    (CrossTableMachine.crossTable a R I hr rev quota h).right =
      Data.list ((BitmapLabels.labels bs 0).map fun y => rowData (known a R I hr rev quota h y)) := by
  rw [BitmapLabels.sorted_set bs _ rep]
  dsimp only [CrossTableMachine.crossTable,Data.right]
  congr 1
  apply List.map_congr_left
  intro y hy
  simp [known,CrossTableMachine.learned,Array.layout,hy,rowData,CrossTableMachine.goodRows]

end OptimalSorting.PrecedenceMatrixMachine
