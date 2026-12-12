import GeneralizedSorting.MachineAdjacentMove
import GeneralizedSorting.MachineMemorySize

namespace GeneralizedSorting.Machine

def extensionStepInitial {N : ℕ} (Q : Finset (Fin N × Fin N)) (rank : Equiv.Perm (Fin N))
    (k : ℕ) (coin : Bool) : Store 19 :=
  fun r => if r = 8 then columnsData (directedColumns Q)
    else if r = 9 then Data.list (rankValues rank)
    else if r = 10 then Data.unary k
    else if r = 11 then Data.unary N
    else if r = 18 then Data.bit coin else .nil

def extensionStepHeap {N : ℕ} (Q : Finset (Fin N × Fin N)) (rank : Equiv.Perm (Fin N))
    (k : ℕ) (coin : Bool) : HeapState 19 :=
  let q := pack [] (columnsData (directedColumns Q))
  let ranks := pack q.1 (Data.list (rankValues rank))
  let index := pack ranks.1 (Data.unary k)
  let size := pack index.1 (Data.unary N)
  let bit := pack size.1 (Data.bit coin)
  ⟨bit.1, fun r => if r = 8 then q.2 else if r = 9 then ranks.2 else if r = 10 then index.2
    else if r = 11 then size.2 else if r = 18 then bit.2 else 0⟩

theorem extensionStepHeap_rep {N : ℕ} (Q : Finset (Fin N × Fin N)) (rank : Equiv.Perm (Fin N))
    (k : ℕ) (coin : Bool) : StoreRep (extensionStepHeap Q rank k coin) (extensionStepInitial Q rank k coin) := by
  obtain ⟨_, _, hq⟩ := pack_spec [] (columnsData (directedColumns Q))
  obtain ⟨hrq, _, hr⟩ := pack_spec (pack [] (columnsData (directedColumns Q))).1 (Data.list (rankValues rank))
  obtain ⟨hkr, _, hk⟩ := pack_spec (pack (pack [] (columnsData (directedColumns Q))).1
    (Data.list (rankValues rank))).1 (Data.unary k)
  obtain ⟨hNk, _, hN⟩ := pack_spec (pack (pack (pack [] (columnsData (directedColumns Q))).1
    (Data.list (rankValues rank))).1 (Data.unary k)).1 (Data.unary N)
  obtain ⟨hbN, _, hb⟩ := pack_spec (pack (pack (pack (pack [] (columnsData (directedColumns Q))).1
    (Data.list (rankValues rank))).1 (Data.unary k)).1 (Data.unary N)).1 (Data.bit coin)
  intro r
  fin_cases r <;> try exact Represents.nil
  · exact hq.prefix (hrq.trans (hkr.trans (hNk.trans hbN)))
  · exact hr.prefix (hkr.trans (hNk.trans hbN))
  · exact hk.prefix (hNk.trans hbN)
  · exact hN.prefix hbN
  · exact hb

theorem rankValues_nodes {N : ℕ} (rank : Equiv.Perm (Fin N)) :
    (Data.list (rankValues rank)).nodes ≤ N * (N + 1) := by
  have hh := list_nodes_bound (List.finRange N) (fun v => Data.unary (rank v).val) N (by
    intro v _
    simpa only [Data.unary_nodes] using (rank v).isLt.le)
  simpa only [List.length_finRange, rankValues] using hh

theorem extensionStepHeap_size {N : ℕ} (Q : Finset (Fin N × Fin N)) (rank : Equiv.Perm (Fin N))
    (k : ℕ) (coin : Bool) (hk : k ≤ N) :
    (extensionStepHeap Q rank k coin).heap.length ≤ 3 * N ^ 2 + 4 * N + 1 := by
  have hq := columnsData_nodes (directedColumns Q) N (by
    intro col hcol
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hcol
    simp [columnBits_length])
  have hr := rankValues_nodes rank
  have hb : (Data.bit coin).nodes ≤ 1 := by cases coin <;> decide
  simp only [directedColumns_length] at hq
  simp only [extensionStepHeap, (pack_spec _ _).2.1, List.length_nil, Data.unary_nodes]
  nlinarith

theorem extensionStepHeap_bounded {N : ℕ} (Q : Finset (Fin N × Fin N)) (rank : Equiv.Perm (Fin N))
    (k : ℕ) (coin : Bool) : (extensionStepHeap Q rank k coin).heap.Bounded := by
  exact pack_bounded _ _ (pack_bounded _ _ (pack_bounded _ _ (pack_bounded _ _
    (pack_bounded [] _ (by intro p hp; simp at hp)))))

end GeneralizedSorting.Machine
