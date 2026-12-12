import GeneralizedSorting.MachineRankTable

namespace GeneralizedSorting.Machine

/-- Register 17 saves N while the topological loop consumes its fuel. -/
def initialRankRegisters : Fin 8 → Fin 18 := ![15, 14, 2, 3, 4, 5, 6, 17]
theorem initialRankRegisters_injective : Function.Injective initialRankRegisters := by decide

def initialOrderCode : Code 18 := .seq (.op (.copy 17 13))
  (.seq (topoCode.rename Fin.castSucc) (rankTableCode.rename initialRankRegisters))

def initialOrderBudget (N : ℕ) : ℕ := 12 * N ^ 3 + 52 * N ^ 2 + 66 * N + 19

def initialOrderStore {N : ℕ} (Q : Finset (Fin N × Fin N)) : Store 18 :=
  Fin.lastCases .nil (topoInitial Q Finset.univ N)

def initialOrderHeap {N : ℕ} (Q : Finset (Fin N × Fin N)) : HeapState 18 :=
  ⟨(topoHeapInitial Q Finset.univ N).heap, Fin.lastCases 0 (topoHeapInitial Q Finset.univ N).regs⟩

theorem initialOrderHeap_rep {N : ℕ} (Q : Finset (Fin N × Fin N)) :
    StoreRep (initialOrderHeap Q) (initialOrderStore Q) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact Represents.nil
  · simpa [initialOrderHeap, initialOrderStore] using topoHeapInitial_rep Q Finset.univ N j

theorem initialOrderHeap_size {N : ℕ} (Q : Finset (Fin N × Fin N)) :
    (initialOrderHeap Q).heap.length ≤ 2 * N ^ 2 + 4 * N := by
  have hh := topoHeapInitial_size Q Finset.univ N
  change (topoHeapInitial Q Finset.univ N).heap.length ≤ _
  nlinarith

theorem initialOrderHeap_bounded {N : ℕ} (Q : Finset (Fin N × Fin N)) :
    (initialOrderHeap Q).heap.Bounded := topoHeapInitial_bounded Q Finset.univ N

/-- Total on every public directed matrix. On cyclic input the result is the
rank scatter of the partial source-deletion list; no completion is claimed. -/
theorem initialOrderCode_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (s : Store 18)
    (h11 : s 11 = columnsData (directedColumns Q))
    (h12 : s 12 = Data.list ((remainingBits (Finset.univ : Finset (Fin N))).map Data.bit))
    (h13 : s 13 = Data.unary N) :
    ∃ out c, Exec initialOrderCode s out c ∧ c ≤ initialOrderBudget N ∧
      out 14 = Data.list (fillRanks (topoList Q) 0 (List.replicate N Data.nil)) := by
  let a := (Op.copy (17 : Fin 18) 13).apply s
  obtain ⟨small, ct, ht, hct, ht15⟩ := topoCode_correct Q Finset.univ N (a ∘ Fin.castSucc)
    (by simpa [a, Op.apply] using h11) (by simpa [a, Op.apply] using h12) (by simpa [a, Op.apply] using h13)
  obtain ⟨mid, hm, hp⟩ := ht.rename Fin.castSucc (Fin.castSucc_injective 17) a rfl
  have hm15 : mid 15 = Data.list ((topoList Q).map (fun v => Data.unary v.val)) := (congrFun hp 15).trans ht15
  have hm17 : mid 17 = Data.unary N := by simpa [a, Op.apply] using (hm.frame 17 (by decide)).trans h13
  obtain ⟨smallOut, cr, hr, hcr, hr1⟩ := rankTableCode_exec (topoList Q) (mid ∘ initialRankRegisters) hm15 hm17
  obtain ⟨out, ho, hop⟩ := hr.rename initialRankRegisters initialRankRegisters_injective mid rfl
  refine ⟨out, ct + cr + 3, ?_, ?_, (congrFun hop 1).trans hr1⟩
  · have hh := Exec.seq (Exec.op (.copy 17 13) s) (Exec.seq hm ho)
    convert hh using 1
    omega
  · have hl : (topoList Q).length ≤ N := topoListFuel_length_le Q N Finset.univ
    simp only [initialOrderBudget]
    nlinarith

/-- Exact initialRank table from public Q only; the extension witness is used
solely in the specification proof. -/
theorem initialOrderCode_correct {N : ℕ} (Q : Finset (Fin N × Fin N)) (h : Nonempty (Extension Q)) :
    ∃ out c, Exec initialOrderCode (initialOrderStore Q) out c ∧ c ≤ initialOrderBudget N ∧
      out 14 = initialRankData Q h := by
  obtain ⟨out, c, he, hc, ho⟩ := initialOrderCode_exec Q (initialOrderStore Q) rfl rfl rfl
  exact ⟨out, c, he, hc, by simpa only [fillRanks_topoList, initialRankData] using ho⟩

end GeneralizedSorting.Machine
