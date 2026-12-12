import GeneralizedSorting.MachineTopological
import GeneralizedSorting.MachineRegisters

namespace GeneralizedSorting.Machine

def topoInitial {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N)) (fuel : ℕ) : Store 17 :=
  ![.nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil,
    columnsData (directedColumns Q), Data.list ((remainingBits S).map Data.bit), Data.unary fuel,
    .nil, .nil, .nil]

/-- A representation map, not yet a charged external-input constructor. -/
def topoHeapInitial {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N)) (fuel : ℕ) : HeapState 17 :=
  let q := pack [] (columnsData (directedColumns Q))
  let mask := pack q.1 (Data.list ((remainingBits S).map Data.bit))
  let counter := pack mask.1 (Data.unary fuel)
  ⟨counter.1, ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, q.2, mask.2, counter.2, 0, 0, 0]⟩

theorem topoHeapInitial_rep {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N)) (fuel : ℕ) :
    StoreRep (topoHeapInitial Q S fuel) (topoInitial Q S fuel) := by
  obtain ⟨_, _, hq⟩ := pack_spec [] (columnsData (directedColumns Q))
  obtain ⟨hmq, _, hm⟩ := pack_spec (pack [] (columnsData (directedColumns Q))).1
    (Data.list ((remainingBits S).map Data.bit))
  obtain ⟨hfm, _, hf⟩ := pack_spec
    (pack (pack [] (columnsData (directedColumns Q))).1 (Data.list ((remainingBits S).map Data.bit))).1
    (Data.unary fuel)
  intro r
  fin_cases r <;> first | exact hq.prefix (hmq.trans hfm) | exact hm.prefix hfm | exact hf | exact Represents.nil

theorem columnsData_nodes (cols : List (List Bool)) (N : ℕ) (h : ∀ col ∈ cols, col.length ≤ N) :
    (columnsData cols).nodes ≤ cols.length * (2 * N + 1) := by
  induction cols with
  | nil => simp [columnsData, Data.list, Data.nodes]
  | cons col cols ih =>
    have hc := bit_list_nodes col
    have hlen := h col (by simp)
    have ht := ih (fun c hc => h c (by simp [hc]))
    change 1 + (Data.list (col.map Data.bit)).nodes + (columnsData cols).nodes ≤ (col :: cols).length * (2 * N + 1)
    simp only [List.length_cons]
    nlinarith

theorem topoHeapInitial_size {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N)) (fuel : ℕ) :
    (topoHeapInitial Q S fuel).heap.length ≤ 2 * N * N + 3 * N + fuel := by
  have hq := columnsData_nodes (directedColumns Q) N (by
    intro col hcol
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hcol
    simp [columnBits_length])
  have hm := bit_list_nodes (remainingBits S)
  simp only [directedColumns_length] at hq
  simp only [remainingBits_length] at hm
  simp only [topoHeapInitial, (pack_spec _ _).2.1, List.length_nil, Data.unary_nodes]
  nlinarith

theorem topoHeapInitial_bounded {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N)) (fuel : ℕ) :
    (topoHeapInitial Q S fuel).heap.Bounded := by
  exact pack_bounded _ _ (pack_bounded _ _ (pack_bounded [] _ (by intro p hp; simp at hp)))

def topoSourceBudget (N fuel : ℕ) : ℕ := fuel * (12 * N * N + 38 * N + 46) + 7

theorem topoInitial_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N)) (fuel : ℕ) :
    ∃ out c, Exec topoCode (topoInitial Q S fuel) out c ∧ c ≤ topoSourceBudget N fuel ∧
      out 15 = Data.list ((topoListFuel Q fuel S).map (fun v => Data.unary v.val)) :=
  topoCode_correct Q S fuel _ rfl rfl rfl

/-- With enough fuel and a compatible order, this is the exact public initial
list used by the sampler. No compatible rank is a machine input. -/
theorem topoInitial_complete {N : ℕ} (Q : Finset (Fin N × Fin N)) (h : Nonempty (Extension Q)) :
    ∃ out c, Exec topoCode (topoInitial Q Finset.univ N) out c ∧ c ≤ topoSourceBudget N N ∧
      out 15 = Data.list ((topoList Q).map (fun v => Data.unary v.val)) ∧
      (topoList Q).length = N ∧ (topoList Q).Nodup ∧
      ∀ u v, (u, v) ∈ Q → (topoList Q).idxOf u < (topoList Q).idxOf v := by
  obtain ⟨out, c, he, hc, ho⟩ := topoInitial_exec Q Finset.univ N
  exact ⟨out, c, he, hc, ho, topoList_length Q h, topoList_nodup Q h,
    fun _ _ huv => topoList_order Q h huv⟩

end GeneralizedSorting.Machine
