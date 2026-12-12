import GeneralizedSorting.MachineSourceScan
import GeneralizedSorting.InitialExtension

namespace GeneralizedSorting.Machine

/-- Explicit public membership bits; no hidden order is encoded. -/
def remainingBits {N : ℕ} (S : Finset (Fin N)) : List Bool :=
  (List.finRange N).map (fun u => decide (u ∈ S))

def columnBits {N : ℕ} (Q : Finset (Fin N × Fin N)) (v : Fin N) : List Bool :=
  (List.finRange N).map (fun u => decide ((u, v) ∈ Q))

def directedColumns {N : ℕ} (Q : Finset (Fin N × Fin N)) : List (List Bool) :=
  (List.finRange N).map (columnBits Q)

theorem remainingBits_length {N : ℕ} (S : Finset (Fin N)) : (remainingBits S).length = N := by
  simp [remainingBits]

theorem columnBits_length {N : ℕ} (Q : Finset (Fin N × Fin N)) (v : Fin N) :
    (columnBits Q v).length = N := by simp [columnBits]

theorem directedColumns_length {N : ℕ} (Q : Finset (Fin N × Fin N)) :
    (directedColumns Q).length = N := by simp [directedColumns]

theorem noOverlap_maps {α : Type*} (xs : List α) (f g : α → Bool) :
    noOverlap (xs.map f) (xs.map g) = true ↔ ∀ x ∈ xs, ¬ (f x = true ∧ g x = true) := by
  induction xs with
  | nil => simp [noOverlap]
  | cons x xs ih =>
    cases hf : f x <;> cases hg : g x <;> simp [noOverlap, hf, hg, ih]

theorem noOverlap_column {N : ℕ} (Q : Finset (Fin N × Fin N))
    (S : Finset (Fin N)) (v : Fin N) :
    noOverlap (remainingBits S) (columnBits Q v) = true ↔ ∀ u ∈ S, (u, v) ∉ Q := by
  rw [remainingBits, columnBits, noOverlap_maps]
  simp

theorem sourceScan_maps {α : Type*} (xs : List α) (mask : List Bool)
    (col : α → List Bool) (flag : α → Bool) (value : α → ℕ) (k : ℕ)
    (hvalues : xs.map value = List.range' k xs.length) :
    sourceScan mask (xs.map col) (xs.map flag) k =
      (xs.find? (fun x => flag x && noOverlap mask (col x))).map value := by
  induction xs generalizing k with
  | nil => simp [sourceScan]
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hvalues
    simp only [List.map_cons, sourceScan, List.headD_cons, List.tail_cons, List.find?_cons]
    cases h : flag x && noOverlap mask (col x) with
    | false => simpa [h] using ih (k + 1) hvalues.2
    | true => simp [hvalues.1]

theorem sourceScan_eq_pickSource {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N)) :
    sourceScan (remainingBits S) (directedColumns Q) (remainingBits S) 0 =
      (pickSource Q S).map Fin.val := by
  have hh := sourceScan_maps (List.finRange N) (remainingBits S) (columnBits Q)
    (fun v => decide (v ∈ S)) Fin.val 0 (by simp [List.map_coe_finRange, List.range'_eq_map_range])
  have hp : (fun v => decide (v ∈ S) && noOverlap (remainingBits S) (columnBits Q v)) =
      (fun v => decide (sourceCandidate Q S v)) := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp [noOverlap_column, sourceCandidate]
  rw [hp] at hh
  exact hh

theorem remainingBits_erase {N : ℕ} (S : Finset (Fin N)) (v : Fin N) :
    remainingBits (S.erase v) = (remainingBits S).set v.val false := by
  apply List.ext_getElem
  · simp [remainingBits_length]
  · intro i hi hj
    simp only [remainingBits_length] at hi
    simp [remainingBits, List.getElem_set, Finset.mem_erase, Fin.ext_iff]
    by_cases h : i = v.val <;> simp_all [eq_comm]

/-- All-input refinement, including cyclic inputs and an empty remaining set. -/
theorem pickSourceCode_correct {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N))
    (s : Store 11) (h0 : s 0 = columnsData (directedColumns Q))
    (h1 : s 1 = Data.list ((remainingBits S).map Data.bit)) :
    ∃ out c, Exec pickSourceCode s out c ∧ c ≤ 12 * N * N + 24 * N + 9 ∧
      out 4 = Data.optionUnary ((pickSource Q S).map Fin.val) := by
  obtain ⟨out, c, he, hc, ho⟩ := pickSourceCode_exec (remainingBits S) (directedColumns Q) s h0 h1
  refine ⟨out, c, he, ?_, ?_⟩
  · simp only [remainingBits_length, directedColumns_length] at hc
    nlinarith
  · simpa only [sourceScan_eq_pickSource] using ho

end GeneralizedSorting.Machine
