import GeneralizedSorting.MachineRetry
import GeneralizedSorting.MachineMemorySize

namespace GeneralizedSorting.Machine

def retryInitial (m t : ℕ) (bits : List (Fin 2)) : Store 13 :=
  fun r => if r = 7 then Data.unary m
    else if r = 8 then Data.list (bits.map (fun b => Data.unary b.val))
    else if r = 12 then Data.unary t else .nil

def retryHeap (m t : ℕ) (bits : List (Fin 2)) : HeapState 13 :=
  let a := pack [] (Data.unary m)
  let b := pack a.1 (Data.list (bits.map (fun d => Data.unary d.val)))
  let c := pack b.1 (Data.unary t)
  ⟨c.1, fun r => if r = 7 then a.2 else if r = 8 then b.2 else if r = 12 then c.2 else 0⟩

theorem retryHeap_rep (m t : ℕ) (bits : List (Fin 2)) :
    StoreRep (retryHeap m t bits) (retryInitial m t bits) := by
  obtain ⟨_, _, ha⟩ := pack_spec [] (Data.unary m)
  obtain ⟨hba, _, hb⟩ := pack_spec (pack [] (Data.unary m)).1 (Data.list (bits.map (fun d => Data.unary d.val)))
  obtain ⟨hcb, _, hc⟩ := pack_spec (pack (pack [] (Data.unary m)).1
    (Data.list (bits.map (fun d => Data.unary d.val)))).1 (Data.unary t)
  intro r
  fin_cases r <;> try exact Represents.nil
  · exact ha.prefix (hba.trans hcb)
  · exact hb.prefix hcb
  · exact hc

theorem digitList_nodes (bits : List (Fin 2)) :
    (Data.list (bits.map (fun b => Data.unary b.val))).nodes ≤ 2 * bits.length := by
  have hh := list_nodes_bound bits (fun b => Data.unary b.val) 1 (by
    intro b _
    have hb := b.isLt
    simp only [Data.unary_nodes]
    omega)
  simpa [Nat.mul_comm] using hh

theorem retryHeap_size (m t : ℕ) (bits : List (Fin 2)) :
    (retryHeap m t bits).heap.length ≤ m + 2 * bits.length + t := by
  have hh := digitList_nodes bits
  simp only [retryHeap, (pack_spec _ _).2.1, List.length_nil, Data.unary_nodes]
  omega

theorem retryHeap_bounded (m t : ℕ) (bits : List (Fin 2)) : (retryHeap m t bits).heap.Bounded := by
  exact pack_bounded _ _ (pack_bounded _ _ (pack_bounded [] _ (by intro p hp; simp at hp)))

end GeneralizedSorting.Machine
