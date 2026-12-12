import GeneralizedSorting.RamHeap
import GeneralizedSorting.RamBlocks

namespace GeneralizedSorting.RAM

def codeSize {R : ℕ} : Machine.Code R → ℕ
  | .skip => 1
  | .op instruction => (compileHeapOp instruction).length
  | .seq a b => codeSize a + codeSize b
  | .branch _ a b => 1 + codeSize a + codeSize b
  | .loop _ body => 1 + codeSize body

/-- Compile structured control to a flat code array. No runtime syntax stack. -/
def compile {R : ℕ} : Machine.Code R → ℕ → ℕ → Program (R + 1)
  | .skip, _, continuation => [.jump continuation]
  | .op instruction, start, continuation => assemble (compileHeapOp instruction) start continuation
  | .seq a b, start, continuation =>
      compile a start (start + codeSize a) ++ compile b (start + codeSize a) continuation
  | .branch r a b, start, continuation =>
      .branchZero r.castSucc (start + 1) (start + 1 + codeSize a) ::
        (compile a (start + 1) continuation ++ compile b (start + 1 + codeSize a) continuation)
  | .loop r body, start, continuation =>
      .branchZero r.castSucc continuation (start + 1) :: compile body (start + 1) start

theorem compile_length {R : ℕ} (code : Machine.Code R) (start continuation : ℕ) :
    (compile code start continuation).length = codeSize code := by
  induction code generalizing start continuation with
  | skip => rfl
  | op instruction => exact assemble_length _ _ _
  | seq a b iha ihb => simp only [compile, codeSize, List.length_append, iha, ihb]
  | branch r a b iha ihb => simp only [compile, codeSize, List.length_cons, List.length_append, iha, ihb]; omega
  | loop r body ih => simp only [compile, codeSize, List.length_cons, ih]; omega

theorem codeSize_pos {R : ℕ} (code : Machine.Code R) : 0 < codeSize code := by
  induction code with
  | skip => simp [codeSize]
  | op instruction => exact (compileHeapOp_length instruction).1
  | seq a b iha ihb => dsimp [codeSize]; omega
  | branch r a b iha ihb => dsimp [codeSize]; omega
  | loop r body ih => dsimp [codeSize]; omega

theorem compile_exec {R : ℕ} {code : Machine.Code R} {s t : Machine.Store R} {cost : ℕ}
    (he : Machine.Exec code s t cost) (p : Program (R + 1)) (start continuation : ℕ)
    (hc : Contains p start (compile code start continuation))
    (h : Machine.HeapState R) (hr : Machine.StoreRep h s) :
    ∃ out n, Steps p n ⟨start, encodeHeap h⟩ ⟨continuation, encodeHeap out⟩ ∧
      Machine.StoreRep out t ∧ n ≤ 4 * cost := by
  induction he generalizing start continuation h with
  | skip s =>
    refine ⟨h, 1, ?_, hr, by omega⟩
    exact Steps.succ (by simp [step, hc.head]) (Steps.zero _)
  | op instruction s =>
    have hlen := compileHeapOp_length instruction
    have hn : compileHeapOp instruction ≠ [] := by intro hn; simp [hn] at hlen
    have hs := assemble_steps (compileHeapOp instruction) start continuation p hn hc (encodeHeap h)
    rw [compileHeapOp_execute] at hs
    exact ⟨instruction.heapApply h, (compileHeapOp instruction).length, hs,
      instruction.heapApply_rep h s hr, hlen.2⟩
  | @seq a b s mid t ca cb ha hb iha ihb =>
    have hca : Contains p start (compile a start (start + codeSize a)) := hc.append_left
    have hcb : Contains p (start + codeSize a) (compile b (start + codeSize a) continuation) := by
      simpa only [compile_length] using hc.append_right
    obtain ⟨heapMid, na, hsa, hra, hna⟩ := iha start (start + codeSize a) hca h hr
    obtain ⟨heapOut, nb, hsb, hrb, hnb⟩ := ihb (start + codeSize a) continuation hcb heapMid hra
    exact ⟨heapOut, na + nb, hsa.trans hsb, hrb, by omega⟩
  | @branch_nil r a b s t c hz he ih =>
    have hrz : h.regs r = 0 := (hr r).zero_iff.mpr hz
    have hca : Contains p (start + 1) (compile a (start + 1) continuation) := hc.tail.append_left
    obtain ⟨out, n, hs, ho, hn⟩ := ih (start + 1) continuation hca h hr
    refine ⟨out, n + 1, Steps.succ ?_ hs, ho, by omega⟩
    simp [step, hc.head, encodeHeap, hrz]
  | @branch_pair r a b s t x y c hz he ih =>
    have hrnz : h.regs r ≠ 0 := by
      intro hh
      have hn := (hr r).zero_iff.mp hh
      rw [hz] at hn
      cases hn
    have hcb : Contains p (start + 1 + codeSize a) (compile b (start + 1 + codeSize a) continuation) := by
      simpa only [compile_length] using hc.tail.append_right
    obtain ⟨out, n, hs, ho, hn⟩ := ih (start + 1 + codeSize a) continuation hcb h hr
    refine ⟨out, n + 1, Steps.succ ?_ hs, ho, by omega⟩
    simp [step, hc.head, encodeHeap, hrnz]
  | @loop_nil r body s hz =>
    have hrz : h.regs r = 0 := (hr r).zero_iff.mpr hz
    refine ⟨h, 1, Steps.succ ?_ (Steps.zero _), hr, by omega⟩
    simp [step, hc.head, encodeHeap, hrz]
  | @loop_pair r body s mid t x y cb ct hz hb ht ihb iht =>
    have hrnz : h.regs r ≠ 0 := by
      intro hh
      have hn := (hr r).zero_iff.mp hh
      rw [hz] at hn
      cases hn
    have hcb : Contains p (start + 1) (compile body (start + 1) start) := hc.tail
    obtain ⟨heapMid, nb, hsb, hrb, hnb⟩ := ihb (start + 1) start hcb h hr
    obtain ⟨heapOut, nt, hst, hrt, hnt⟩ := iht start continuation hc heapMid hrb
    refine ⟨heapOut, (nb + nt) + 1, Steps.succ ?_ (hsb.trans hst), hrt, by omega⟩
    simp [step, hc.head, encodeHeap, hrnz]

end GeneralizedSorting.RAM
