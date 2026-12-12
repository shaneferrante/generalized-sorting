import GeneralizedSorting.MachineSamplerSetup
import GeneralizedSorting.MachineSampleHeap

namespace GeneralizedSorting.Machine

def publicSamplerInitial {N : ℕ} (Q : Finset (Fin N × Fin N)) (p : ℕ) : Store 26 :=
  fun r => if r = 19 then columnsData (directedColumns Q) else if r = 21 then Data.unary p
    else if r = 22 then Data.unary N else .nil

/-- Public Q, N and precision only. No rank, mask, count or random bits. -/
def publicSamplerHeap {N : ℕ} (Q : Finset (Fin N × Fin N)) (p : ℕ) : HeapState 26 :=
  let q := pack [] (columnsData (directedColumns Q))
  let n := pack q.1 (Data.unary N)
  let precision := pack n.1 (Data.unary p)
  ⟨precision.1, fun r => if r = 19 then q.2 else if r = 21 then precision.2 else if r = 22 then n.2 else 0⟩

theorem publicSamplerHeap_rep {N : ℕ} (Q : Finset (Fin N × Fin N)) (p : ℕ) :
    StoreRep (publicSamplerHeap Q p) (publicSamplerInitial Q p) := by
  let q := pack [] (columnsData (directedColumns Q))
  let n := pack q.1 (Data.unary N)
  obtain ⟨_, _, hq⟩ := pack_spec [] (columnsData (directedColumns Q))
  obtain ⟨hnq, _, hn⟩ := pack_spec q.1 (Data.unary N)
  obtain ⟨hpn, _, hp⟩ := pack_spec n.1 (Data.unary p)
  intro r
  fin_cases r <;> try exact Represents.nil
  · exact hq.prefix (hnq.trans hpn)
  · exact hp
  · exact hn.prefix hpn

theorem publicSamplerHeap_size {N : ℕ} (Q : Finset (Fin N × Fin N)) (p : ℕ) :
    (publicSamplerHeap Q p).heap.length ≤ 2 * N ^ 2 + 2 * N + p := by
  have hq := columnsData_nodes (directedColumns Q) N (by
    intro col hc
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
    simp [columnBits_length])
  simp only [directedColumns_length] at hq
  simp only [publicSamplerHeap, (pack_spec _ _).2.1, List.length_nil, Data.unary_nodes]
  nlinarith

theorem publicSamplerHeap_bounded {N : ℕ} (Q : Finset (Fin N × Fin N)) (p : ℕ) :
    (publicSamplerHeap Q p).heap.Bounded := by
  exact pack_bounded _ _ (pack_bounded _ _ (pack_bounded [] _ (by intro q hq; simp at hq)))

end GeneralizedSorting.Machine
