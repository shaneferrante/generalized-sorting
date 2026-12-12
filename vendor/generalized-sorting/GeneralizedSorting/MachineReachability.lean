import GeneralizedSorting.MachineReachSeed

namespace GeneralizedSorting.Machine

def reachIterRegisters : Fin 16 → Fin 18 := Fin.castLE (by decide)
theorem reachIterRegisters_injective : Function.Injective reachIterRegisters := by decide

/-- Inputs Q12,A13,u16,N17; output reachable-set mask14. -/
def reachabilityCode : Code 18 := .seq reachSeedCode
  (.seq (.op (.copy 15 17)) (reachIterCode.rename reachIterRegisters))

def reachabilityBudget (N : ℕ) : ℕ := 12 * N ^ 3 + 33 * N ^ 2 + 44 * N + 34

theorem reachabilityCode_correct {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N))
    (u : Fin N) (s : Store 18) (h12 : s 12 = columnsData (directedColumns Q))
    (h13 : s 13 = Data.list ((remainingBits A).map Data.bit))
    (h16 : s 16 = Data.unary u.val) (h17 : s 17 = Data.unary N) :
    ∃ out c, Exec reachabilityCode s out c ∧ c ≤ reachabilityBudget N ∧
      out 14 = Data.list ((remainingBits (reachableSet Q A u)).map Data.bit) := by
  obtain ⟨mid, cs, hs, hcs, hs14⟩ := reachSeedCode_correct A u s h13 h16 h17
  have hs12 := (hs.frame 12 (by decide)).trans h12
  have hs13 := (hs.frame 13 (by decide)).trans h13
  have hs17 := (hs.frame 17 (by decide)).trans h17
  let a := (Op.copy (15 : Fin 18) 17).apply mid
  obtain ⟨small, ci, hi, hci, hi14, _⟩ := reachIterCode_correct Q A (if u ∈ A then {u} else ∅) N (a ∘ reachIterRegisters)
    (by simpa [a, Op.apply, reachIterRegisters] using hs12)
    (by simpa [a, Op.apply, reachIterRegisters] using hs13)
    (by simpa [a, Op.apply, reachIterRegisters] using hs14)
    (by simpa [a, Op.apply, reachIterRegisters] using hs17)
  obtain ⟨out, ho, hp⟩ := hi.rename reachIterRegisters reachIterRegisters_injective a rfl
  refine ⟨out, cs + ci + 3, ?_, ?_, (congrFun hp 14).trans hi14⟩
  · have hh := Exec.seq hs (Exec.seq (Exec.op (.copy 15 17) mid) ho)
    convert hh using 1
    omega
  · simp only [reachabilityBudget]
    nlinarith

def reachabilityInitial {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N)) (u : Fin N) : Store 18 :=
  fun r => if r = 12 then columnsData (directedColumns Q)
    else if r = 13 then Data.list ((remainingBits A).map Data.bit)
    else if r = 16 then Data.unary u.val
    else if r = 17 then Data.unary N
    else .nil

def reachabilityHeap {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N)) (u : Fin N) : HeapState 18 :=
  let q := pack [] (columnsData (directedColumns Q))
  let active := pack q.1 (Data.list ((remainingBits A).map Data.bit))
  let vertex := pack active.1 (Data.unary u.val)
  let size := pack vertex.1 (Data.unary N)
  ⟨size.1, fun r => if r = 12 then q.2 else if r = 13 then active.2
    else if r = 16 then vertex.2 else if r = 17 then size.2 else 0⟩

theorem reachabilityHeap_rep {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N)) (u : Fin N) :
    StoreRep (reachabilityHeap Q A u) (reachabilityInitial Q A u) := by
  obtain ⟨_, _, hq⟩ := pack_spec [] (columnsData (directedColumns Q))
  obtain ⟨haq, _, ha⟩ := pack_spec (pack [] (columnsData (directedColumns Q))).1
    (Data.list ((remainingBits A).map Data.bit))
  obtain ⟨hua, _, hu⟩ := pack_spec
    (pack (pack [] (columnsData (directedColumns Q))).1 (Data.list ((remainingBits A).map Data.bit))).1
    (Data.unary u.val)
  obtain ⟨hNu, _, hN⟩ := pack_spec
    (pack (pack (pack [] (columnsData (directedColumns Q))).1
      (Data.list ((remainingBits A).map Data.bit))).1 (Data.unary u.val)).1 (Data.unary N)
  intro r
  fin_cases r <;> first | exact hq.prefix (haq.trans (hua.trans hNu)) | exact ha.prefix (hua.trans hNu) |
    exact hu.prefix hNu | exact hN | exact Represents.nil

theorem reachabilityHeap_size {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N)) (u : Fin N) :
    (reachabilityHeap Q A u).heap.length ≤ 2 * N ^ 2 + 5 * N := by
  have hq := columnsData_nodes (directedColumns Q) N (by
    intro col hcol
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hcol
    simp [columnBits_length])
  have ha := bit_list_nodes (remainingBits A)
  simp only [directedColumns_length] at hq
  simp only [remainingBits_length] at ha
  have hu := u.isLt
  simp only [reachabilityHeap, (pack_spec _ _).2.1, List.length_nil, Data.unary_nodes]
  nlinarith

theorem reachabilityHeap_bounded {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N)) (u : Fin N) :
    (reachabilityHeap Q A u).heap.Bounded := by
  exact pack_bounded _ _ (pack_bounded _ _ (pack_bounded _ _ (pack_bounded [] _ (by intro p hp; simp at hp))))

end GeneralizedSorting.Machine
