import GeneralizedSorting.MachineSampleWalk
import GeneralizedSorting.MachineRetryHeap
import GeneralizedSorting.MachineAdjacentHeap

namespace GeneralizedSorting.Machine

def sampleWalkInitial {N : ℕ} (Q : Finset (Fin N × Fin N)) (rank : Equiv.Perm (Fin N))
    (trials steps : ℕ) (bits : List (Fin 2)) : Store 26 :=
  fun r => if r = 19 then columnsData (directedColumns Q)
    else if r = 20 then Data.list (rankValues rank) else if r = 22 then Data.unary N
    else if r = 23 then Data.unary trials else if r = 24 then Data.list (bits.map (fun b => Data.unary b.val))
    else if r = 25 then Data.unary steps else .nil

def sampleWalkHeap {N : ℕ} (Q : Finset (Fin N × Fin N)) (rank : Equiv.Perm (Fin N))
    (trials steps : ℕ) (bits : List (Fin 2)) : HeapState 26 :=
  let q := pack [] (columnsData (directedColumns Q))
  let r := pack q.1 (Data.list (rankValues rank))
  let n := pack r.1 (Data.unary N)
  let t := pack n.1 (Data.unary trials)
  let b := pack t.1 (Data.list (bits.map (fun b => Data.unary b.val)))
  let s := pack b.1 (Data.unary steps)
  ⟨s.1, fun i => if i = 19 then q.2 else if i = 20 then r.2 else if i = 22 then n.2
    else if i = 23 then t.2 else if i = 24 then b.2 else if i = 25 then s.2 else 0⟩

theorem sampleWalkHeap_rep {N : ℕ} (Q : Finset (Fin N × Fin N)) (rank : Equiv.Perm (Fin N))
    (trials steps : ℕ) (bits : List (Fin 2)) :
    StoreRep (sampleWalkHeap Q rank trials steps bits) (sampleWalkInitial Q rank trials steps bits) := by
  let q := pack [] (columnsData (directedColumns Q))
  let r := pack q.1 (Data.list (rankValues rank))
  let n := pack r.1 (Data.unary N)
  let t := pack n.1 (Data.unary trials)
  let b := pack t.1 (Data.list (bits.map (fun b => Data.unary b.val)))
  obtain ⟨_, _, hq⟩ := pack_spec [] (columnsData (directedColumns Q))
  obtain ⟨hrq, _, hr⟩ := pack_spec q.1 (Data.list (rankValues rank))
  obtain ⟨hnr, _, hn⟩ := pack_spec r.1 (Data.unary N)
  obtain ⟨htn, _, ht⟩ := pack_spec n.1 (Data.unary trials)
  obtain ⟨hbt, _, hb⟩ := pack_spec t.1 (Data.list (bits.map (fun b => Data.unary b.val)))
  obtain ⟨hsb, _, hs⟩ := pack_spec b.1 (Data.unary steps)
  intro i
  fin_cases i <;> try exact Represents.nil
  · exact hq.prefix (hrq.trans (hnr.trans (htn.trans (hbt.trans hsb))))
  · exact hr.prefix (hnr.trans (htn.trans (hbt.trans hsb)))
  · exact hn.prefix (htn.trans (hbt.trans hsb))
  · exact ht.prefix (hbt.trans hsb)
  · exact hb.prefix hsb
  · exact hs

theorem sampleWalkHeap_size {N : ℕ} (Q : Finset (Fin N × Fin N)) (rank : Equiv.Perm (Fin N))
    (trials steps : ℕ) (bits : List (Fin 2)) :
    (sampleWalkHeap Q rank trials steps bits).heap.length ≤
      3 * N ^ 2 + 3 * N + trials + steps + 2 * bits.length := by
  have hq := columnsData_nodes (directedColumns Q) N (by
    intro col hcol
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hcol
    simp [columnBits_length])
  have hr := rankValues_nodes rank
  have hb := digitList_nodes bits
  simp only [directedColumns_length] at hq
  simp only [sampleWalkHeap, (pack_spec _ _).2.1, List.length_nil, Data.unary_nodes]
  nlinarith

theorem sampleWalkHeap_bounded {N : ℕ} (Q : Finset (Fin N × Fin N)) (rank : Equiv.Perm (Fin N))
    (trials steps : ℕ) (bits : List (Fin 2)) : (sampleWalkHeap Q rank trials steps bits).heap.Bounded := by
  exact pack_bounded _ _ (pack_bounded _ _ (pack_bounded _ _ (pack_bounded _ _
    (pack_bounded _ _ (pack_bounded [] _ (by intro p hp; simp at hp))))))

end GeneralizedSorting.Machine
