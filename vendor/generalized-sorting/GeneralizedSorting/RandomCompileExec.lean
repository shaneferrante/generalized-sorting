import GeneralizedSorting.RandomCompileCoin

namespace GeneralizedSorting.RandomRAM

/-- Compilation inlines every pure routine and coin/control block. The heap is
shared throughout, and the environmental offset is preserved exactly. -/
theorem BlockExec.compile {R : ℕ} {tape : ℕ → Fin 2} {code : Block R}
    {s t : Machine.Store R} {oa ob cost : ℕ} (he : BlockExec tape code s oa t ob cost)
    (p : Program (R + 1)) (start continuation : ℕ) (hc : Contains p start (code.compile start continuation))
    (h : Machine.HeapState R) (hr : Machine.StoreRep h s) :
    ∃ out n, Steps p tape n (⟨start, RAM.encodeHeap h⟩, oa) (⟨continuation, RAM.encodeHeap out⟩, ob) ∧
      Machine.StoreRep out t ∧ n ≤ 7 * cost := by
  induction he generalizing start continuation h with
  | pure he offset =>
    obtain ⟨out, n, hs, ho, hn⟩ := RAM.compile_exec he (erase p) start continuation hc.erase_pure h hr
    exact ⟨out, n, pure_steps hs tape offset, ho, by omega⟩
  | coin r s offset => exact coinCode_exec r s p start continuation hc h hr tape offset
  | @seq a b s mid t oa ob oc ca cb ha hb iha ihb =>
    have hca : Contains p start (a.compile start (start + a.codeSize)) := hc.append_left
    have hcb : Contains p (start + a.codeSize) (b.compile (start + a.codeSize) continuation) := by
      simpa only [Block.compile_length] using hc.append_right
    obtain ⟨heapMid, na, hsa, hra, hna⟩ := iha start (start + a.codeSize) hca h hr
    obtain ⟨heapOut, nb, hsb, hrb, hnb⟩ := ihb (start + a.codeSize) continuation hcb heapMid hra
    exact ⟨heapOut, na + nb, hsa.trans hsb, hrb, by omega⟩
  | @branch_nil r a b s t oa ob cost hz he ih =>
    have hrz : h.regs r = 0 := (hr r).zero_iff.mpr hz
    have hca : Contains p (start + 1) (a.compile (start + 1) continuation) := hc.tail.append_left
    obtain ⟨out, n, hs, ho, hn⟩ := ih (start + 1) continuation hca h hr
    refine ⟨out, n + 1, Steps.succ ?_ hs, ho, by omega⟩
    simp [step, hc.head, pureNext, RAM.encodeHeap, hrz]
  | @branch_pair r a b s t x y oa ob cost hz he ih =>
    have hrnz : h.regs r ≠ 0 := by
      intro hh
      have hn := (hr r).zero_iff.mp hh
      rw [hz] at hn
      cases hn
    have hcb : Contains p (start + 1 + a.codeSize) (b.compile (start + 1 + a.codeSize) continuation) := by
      simpa only [Block.compile_length] using hc.tail.append_right
    obtain ⟨out, n, hs, ho, hn⟩ := ih (start + 1 + a.codeSize) continuation hcb h hr
    refine ⟨out, n + 1, Steps.succ ?_ hs, ho, by omega⟩
    simp [step, hc.head, pureNext, RAM.encodeHeap, hrnz]
  | @loop_nil r body s offset hz =>
    have hrz : h.regs r = 0 := (hr r).zero_iff.mpr hz
    refine ⟨h, 1, Steps.succ ?_ (Steps.zero _), hr, by omega⟩
    simp [step, hc.head, pureNext, RAM.encodeHeap, hrz]
  | @loop_pair r body s mid t x y oa ob oc cb ct hz hb ht ihb iht =>
    have hrnz : h.regs r ≠ 0 := by
      intro hh
      have hn := (hr r).zero_iff.mp hh
      rw [hz] at hn
      cases hn
    have hcb : Contains p (start + 1) (body.compile (start + 1) start) := hc.tail
    obtain ⟨heapMid, nb, hsb, hrb, hnb⟩ := ihb (start + 1) start hcb h hr
    obtain ⟨heapOut, nt, hst, hrt, hnt⟩ := iht start continuation hc heapMid hrb
    refine ⟨heapOut, (nb + nt) + 1, Steps.succ ?_ (hsb.trans hst), hrt, by omega⟩
    simp [step, hc.head, pureNext, RAM.encodeHeap, hrnz]

end GeneralizedSorting.RandomRAM
