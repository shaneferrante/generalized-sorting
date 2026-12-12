import OptimalSorting.Model
import GeneralizedSorting.RamTopological

/-! The coarse predictor and the fallback use the same deterministic source
selection, including on tied sources, as the bounded-word RAM routine. -/
namespace OptimalSorting.TopologicalRAM
open Model Finset GeneralizedSorting GeneralizedSorting.Machine GeneralizedSorting.RAM
variable {n : ℕ}

theorem pick_min (A : Finset (Arc n)) (S : Finset (Vertex n)) (hs : (sources A S).Nonempty) :
    pickSource A S = some ((sources A S).min' hs) := by
  let v := (sources A S).min' hs
  have hv : v ∈ sources A S := min'_mem _ hs
  unfold pickSource
  rw [List.find?_eq_some_iff_getElem]
  have hcan : sourceCandidate A S v := mem_filter.mp hv
  refine ⟨decide_eq_true hcan,v.val,by simp,?_,?_⟩
  · simp [v]
  · intro j hj
    have hj' : j<n := hj.trans v.isLt
    have hh : ¬sourceCandidate A S ⟨j,hj'⟩ := by
      intro he
      have hle := min'_le (sources A S) (⟨j,hj'⟩ : Fin n) (mem_filter.mpr he)
      exact (Nat.not_le_of_lt hj) hle
    simpa using hh

theorem same_list (A : Finset (Arc n)) (S : Finset (Vertex n)) (k : ℕ) :
    topoListFuel A k S = topSort A S k := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    by_cases hs : (sources A S).Nonempty
    · simp only [topoListFuel,pick_min A S hs,topSort,dif_pos hs,ih]
    · have hnone : pickSource A S = none := by
        cases hp : pickSource A S with
        | none => rfl
        | some v => exact (hs ⟨v,mem_filter.mpr (pickSource_spec A S hp)⟩).elim
      simp [topoListFuel,hnone,topSort,hs]

/-- On the adjacency-column and remaining-mask heap, the actual RAM routine
returns the list used by this sorter. The same polynomial bounds cover cycles,
ties, and the empty graph. -/
theorem topSort_machine (A : Finset (Arc n)) (S : Finset (Vertex n)) :
    let machine := topoRamResult A S n
    machine.pc.val = codeSize topoCode ∧
    (∃ out : HeapState 17, WordRep (encodeHeap out) machine.state ∧
      Represents out.heap (machine.state.regs (15 : Fin 18)).val
        (Data.list ((topSort A S n).map (fun v => Data.unary v.val)))) ∧
    4*topoSourceBudget n n = n*(48*n*n+152*n+184)+28 ∧
    2^(topoRamWidth A S n) ≤ 2*(2*n*n+4*n+4*topoSourceBudget n n+codeSize topoCode+20) := by
  obtain ⟨hh,ho⟩ := topoRam_correct A S n
  rw [same_list] at ho
  refine ⟨hh,ho,topoRam_instruction_bound ..,?_⟩
  exact (topoRam_capacity_bound A S n).trans_eq (by ring)

end OptimalSorting.TopologicalRAM
