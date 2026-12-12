import GeneralizedSorting.QueryCompile

namespace GeneralizedSorting.QueryRAM

/-- Every base routine is inlined; queries use charged endpoint conversion.
The same caller heap, exact coin offset and exact query count are preserved. -/
theorem BlockExec.compile {N R : ℕ} {G : Input N} [DecidableRel G.Adj]
    {oracle : Query G → Bool} {tape : ℕ → Fin 2} {c x y : Fin R} {code : Block R}
    {s t : Machine.Store R} {oa ob qa qb cost : ℕ}
    (he : BlockExec G oracle tape c x y code s oa qa t ob qb cost)
    (hcs : c ≠ x ∧ c ≠ y ∧ x ≠ y)
    (p : Program (R + 1)) (start continuation : ℕ)
    (hc : Contains p start (code.compile c x y start continuation))
    (h : Machine.HeapState R) (hr : Machine.StoreRep h s) :
    ∃ out n, Steps G p oracle tape n ⟨⟨start, RAM.encodeHeap h⟩, oa, qa⟩
      ⟨⟨continuation, RAM.encodeHeap out⟩, ob, qb⟩ ∧
      Machine.StoreRep out t ∧ n ≤ 8 * cost := by
  induction he generalizing start continuation h with
  | base he =>
    obtain ⟨out, n, hs, ho, hn⟩ := he.compile (erase p) start continuation hc.erase_base h hr
    exact ⟨out, n, base_steps G p oracle hs _, ho, by omega⟩
  | ask q u v r s offset queries hu hv hz hvs hrs =>
    obtain ⟨out, n, hs, ho, hn⟩ := sourceQueryCode_exec G oracle q u v r c x y hcs hvs hrs
      s hu hv hz p start continuation hc h hr tape offset queries
    exact ⟨out, n, hs, ho, by omega⟩
  | @seq a b s mid t oa ob oc qa qb qc ca cb ha hb iha ihb =>
    have hca : Contains p start (a.compile c x y start (start + a.codeSize)) := hc.append_left
    have hcb : Contains p (start + a.codeSize) (b.compile c x y (start + a.codeSize) continuation) := by
      simpa only [Block.compile_length] using hc.append_right
    obtain ⟨heapMid, na, hsa, hra, hna⟩ := iha start (start + a.codeSize) hca h hr
    obtain ⟨heapOut, nb, hsb, hrb, hnb⟩ := ihb (start + a.codeSize) continuation hcb heapMid hra
    exact ⟨heapOut, na + nb, hsa.trans hsb, hrb, by omega⟩
  | @branch_nil r a b s t oa ob qa qb cost hz he ih =>
    have hrz : h.regs r = 0 := (hr r).zero_iff.mpr hz
    have hca : Contains p (start + 1) (a.compile c x y (start + 1) continuation) := hc.tail.append_left
    obtain ⟨out, n, hs, ho, hn⟩ := ih (start + 1) continuation hca h hr
    refine ⟨out, n + 1, Steps.succ ?_ hs, ho, by omega⟩
    simp [step, hc.head, RandomRAM.pureNext, RAM.encodeHeap, hrz]
  | @branch_pair r a b s t l d oa ob qa qb cost hz he ih =>
    have hrnz : h.regs r ≠ 0 := by
      intro hh
      have hn := (hr r).zero_iff.mp hh
      rw [hz] at hn
      cases hn
    have hcb : Contains p (start + 1 + a.codeSize) (b.compile c x y (start + 1 + a.codeSize) continuation) := by
      simpa only [Block.compile_length] using hc.tail.append_right
    obtain ⟨out, n, hs, ho, hn⟩ := ih (start + 1 + a.codeSize) continuation hcb h hr
    refine ⟨out, n + 1, Steps.succ ?_ hs, ho, by omega⟩
    simp [step, hc.head, RandomRAM.pureNext, RAM.encodeHeap, hrnz]
  | @loop_nil r body s offset queries hz =>
    have hrz : h.regs r = 0 := (hr r).zero_iff.mpr hz
    refine ⟨h, 1, Steps.succ ?_ (Steps.zero _), hr, by omega⟩
    simp [step, hc.head, RandomRAM.pureNext, RAM.encodeHeap, hrz]
  | @loop_pair r body s mid t l d oa ob oc qa qb qc cb ct hz hb ht ihb iht =>
    have hrnz : h.regs r ≠ 0 := by
      intro hh
      have hn := (hr r).zero_iff.mp hh
      rw [hz] at hn
      cases hn
    have hcb : Contains p (start + 1) (body.compile c x y (start + 1) start) := hc.tail
    obtain ⟨heapMid, nb, hsb, hrb, hnb⟩ := ihb (start + 1) start hcb h hr
    obtain ⟨heapOut, nt, hst, hrt, hnt⟩ := iht start continuation hc heapMid hrb
    refine ⟨heapOut, (nb + nt) + 1, Steps.succ ?_ (hsb.trans hst), hrt, by omega⟩
    simp [step, hc.head, RandomRAM.pureNext, RAM.encodeHeap, hrnz]

end GeneralizedSorting.QueryRAM
