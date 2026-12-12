import GeneralizedSorting.MachineReachability

namespace GeneralizedSorting.Machine

def processedWriteRegisters : Fin 5 → Fin 18 := ![0, 14, 11, 3, 4]
theorem processedWriteRegisters_injective : Function.Injective processedWriteRegisters := by decide

/-- Remove the source's own bit after computing reachability. -/
def processedMaskCode : Code 18 := .seq reachabilityCode (.seq (.op (.copy 0 16))
  (.seq (.op (.clear 11)) (writeCode.rename processedWriteRegisters)))

theorem processedMaskCode_correct {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N))
    (u : Fin N) (s : Store 18) (h12 : s 12 = columnsData (directedColumns Q))
    (h13 : s 13 = Data.list ((remainingBits A).map Data.bit))
    (h16 : s 16 = Data.unary u.val) (h17 : s 17 = Data.unary N) :
    ∃ out c, Exec processedMaskCode s out c ∧ c ≤ reachabilityBudget N + 14 * u.val + 14 ∧
      out 14 = Data.list ((remainingBits ((reachableSet Q A u).erase u)).map Data.bit) := by
  obtain ⟨mid, cr, hr, hcr, hr14⟩ := reachabilityCode_correct Q A u s h12 h13 h16 h17
  have hr16 := (hr.frame 16 (by decide)).trans h16
  let a := (Op.copy (0 : Fin 18) 16).apply mid
  let b := (Op.clear (11 : Fin 18)).apply a
  obtain ⟨small, hw, ho⟩ := writeCode_set_exec u.val ((remainingBits (reachableSet Q A u)).map Data.bit)
    (Data.bit false) (b ∘ processedWriteRegisters) (by simp [remainingBits_length])
    (by simpa [b, a, Op.apply, processedWriteRegisters] using hr16)
    (by simpa [b, a, Op.apply, processedWriteRegisters] using hr14)
    (by simp [b, a, Op.apply, processedWriteRegisters, Data.bit])
  obtain ⟨out, hout, hp⟩ := hw.rename processedWriteRegisters processedWriteRegisters_injective b rfl
  refine ⟨out, cr + 14 * u.val + 14, ?_, by omega, ?_⟩
  · have hh := Exec.seq hr (Exec.seq (Exec.op (.copy 0 16) mid) (Exec.seq (Exec.op (.clear 11) a) hout))
    convert hh using 1
    omega
  · simpa only [remainingBits_erase, List.map_set] using (congrFun hp 1).trans ho

def processedLookupRegisters : Fin 3 → Fin 19 := ![0, 1, 2]
theorem processedLookupRegisters_injective : Function.Injective processedLookupRegisters := by decide

/-- Inputs Q12,A13,u16,N17,v18; output bit2 is processedReach Q A u v. -/
def processedReachCode : Code 19 := .seq (processedMaskCode.rename Fin.castSucc)
  (.seq (.op (.copy 0 18)) (.seq (.op (.copy 1 14)) (lookupCode.rename processedLookupRegisters)))

def processedReachBudget (N : ℕ) : ℕ := 12 * N ^ 3 + 33 * N ^ 2 + 62 * N + 56

theorem processedReachCode_correct {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N))
    (u v : Fin N) (s : Store 19) (h12 : s 12 = columnsData (directedColumns Q))
    (h13 : s 13 = Data.list ((remainingBits A).map Data.bit))
    (h16 : s 16 = Data.unary u.val) (h17 : s 17 = Data.unary N) (h18 : s 18 = Data.unary v.val) :
    ∃ out c, Exec processedReachCode s out c ∧ c ≤ processedReachBudget N ∧
      out 2 = Data.bit (decide (processedReach Q A u v)) := by
  obtain ⟨small, cm, hm, hcm, hm14⟩ := processedMaskCode_correct Q A u (s ∘ Fin.castSucc) h12 h13 h16 h17
  obtain ⟨mid, hmid, hp⟩ := hm.rename Fin.castSucc (Fin.castSucc_injective 18) s rfl
  have hmid14 := (congrFun hp 14).trans hm14
  have hmid18 := (hmid.frame 18 (by decide)).trans h18
  let a := (Op.copy (0 : Fin 19) 18).apply mid
  let b := (Op.copy (1 : Fin 19) 14).apply a
  obtain ⟨smallOut, hl, ho, _, _⟩ := lookupCode_exec v.val
    ((remainingBits ((reachableSet Q A u).erase u)).map Data.bit) (b ∘ processedLookupRegisters)
    (by simpa [b, a, Op.apply, processedLookupRegisters] using hmid18)
    (by simpa [b, a, Op.apply, processedLookupRegisters] using hmid14)
  obtain ⟨out, hout, hop⟩ := hl.rename processedLookupRegisters processedLookupRegisters_injective b rfl
  refine ⟨out, cm + 4 * v.val + 8, ?_, ?_, ?_⟩
  · have hh := Exec.seq hmid (Exec.seq (Exec.op (.copy 0 18) mid) (Exec.seq (Exec.op (.copy 1 14) a) hout))
    convert hh using 1
    omega
  · have hu := u.isLt
    have hv := v.isLt
    simp only [processedReachBudget, reachabilityBudget] at *
    omega
  · have hh := (congrFun hop 2).trans ho
    rw [remainingBits_lookup] at hh
    simpa only [processedReach, Finset.mem_erase, ne_comm] using hh

def processedReachInitial {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N)) (u v : Fin N) : Store 19 :=
  Fin.lastCases (Data.unary v.val) (reachabilityInitial Q A u)

def processedReachHeap {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N)) (u v : Fin N) : HeapState 19 :=
  let initial := reachabilityHeap Q A u
  let target := pack initial.heap (Data.unary v.val)
  ⟨target.1, Fin.lastCases target.2 initial.regs⟩

theorem processedReachHeap_rep {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N)) (u v : Fin N) :
    StoreRep (processedReachHeap Q A u v) (processedReachInitial Q A u v) := by
  obtain ⟨hp, _, hv⟩ := pack_spec (reachabilityHeap Q A u).heap (Data.unary v.val)
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [processedReachHeap, processedReachInitial] using hv
  · simpa [processedReachHeap, processedReachInitial] using (reachabilityHeap_rep Q A u j).prefix hp

theorem processedReachHeap_size {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N)) (u v : Fin N) :
    (processedReachHeap Q A u v).heap.length ≤ 2 * N ^ 2 + 6 * N := by
  have hh := reachabilityHeap_size Q A u
  have hv := v.isLt
  simp only [processedReachHeap, (pack_spec _ _).2.1, Data.unary_nodes]
  omega

theorem processedReachHeap_bounded {N : ℕ} (Q : Finset (Fin N × Fin N)) (A : Finset (Fin N)) (u v : Fin N) :
    (processedReachHeap Q A u v).heap.Bounded :=
  pack_bounded _ _ (reachabilityHeap_bounded Q A u)

end GeneralizedSorting.Machine
