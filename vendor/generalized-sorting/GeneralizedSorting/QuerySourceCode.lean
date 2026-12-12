import GeneralizedSorting.QueryAnswerCode
import GeneralizedSorting.RamScratchRestore
import GeneralizedSorting.RamUnaryRegisters
import GeneralizedSorting.GraphEncoding

namespace GeneralizedSorting.QueryRAM

/-- Three initially-zero source scratch registers are restored before the
response is encoded. The allocator is the distinct final machine register. -/
def sourceQueryCode {R : ℕ} (u v r c x y : Fin R) (start continuation : ℕ) : Program (R + 1) :=
  (RAM.unaryRegisterCode u.castSucc c.castSucc x.castSucc start (start + 5)).map pureInstruction ++
  (RAM.unaryRegisterCode v.castSucc c.castSucc y.castSucc (start + 5) (start + 10)).map pureInstruction ++
  [Instruction.ask r.castSucc x.castSucc y.castSucc (start + 11)] ++
  (RAM.assemble (RAM.clearThree c.castSucc x.castSucc y.castSucc) (start + 11) (start + 14)).map pureInstruction ++
  answerCode r (start + 14) continuation

theorem sourceQueryCode_length {R : ℕ} (u v r c x y : Fin R) (start continuation : ℕ) :
    (sourceQueryCode u v r c x y start continuation).length = 20 := by
  simp [sourceQueryCode, RAM.unaryRegisterCode_length, RAM.assemble_length, RAM.clearThree, answerCode_length]

theorem sourceQueryCode_exec {N R : ℕ} (G : Input N) [DecidableRel G.Adj] (oracle : Query G → Bool)
    (q : Query G) (u v r c x y : Fin R)
    (hcs : c ≠ x ∧ c ≠ y ∧ x ≠ y) (hvs : v ≠ c ∧ v ≠ x) (hrs : r ≠ c ∧ r ≠ x ∧ r ≠ y)
    (s : Machine.Store R) (hu : s u = Machine.Data.unary q.tail.val) (hv : s v = Machine.Data.unary q.head.val)
    (hz : s c = .nil ∧ s x = .nil ∧ s y = .nil)
    (p : Program (R + 1)) (start continuation : ℕ)
    (hc : Contains p start (sourceQueryCode u v r c x y start continuation))
    (h : Machine.HeapState R) (hr : Machine.StoreRep h s) (tape : ℕ → Fin 2) (offset queries : ℕ) :
    ∃ out cost, Steps G p oracle tape cost ⟨⟨start, RAM.encodeHeap h⟩, offset, queries⟩
      ⟨⟨continuation, RAM.encodeHeap out⟩, offset, queries + 1⟩ ∧
      Machine.StoreRep out (Function.update s r (Machine.Data.bit (oracle q))) ∧
      cost ≤ 3 * (q.tail.val + q.head.val) + 16 := by
  simp only [sourceQueryCode, List.append_assoc] at hc
  have hc1 := hc.append_left
  have hrest1 := hc.append_right
  simp only [List.length_map, RAM.unaryRegisterCode_length] at hrest1
  have hc2 := hrest1.append_left
  have hrest2 := hrest1.append_right
  simp only [List.length_map, RAM.unaryRegisterCode_length, Nat.add_assoc] at hrest2
  have hqcode : p[start + 10]? = some (.ask r.castSucc x.castSucc y.castSucc (start + 11)) := hrest2.head
  have hrest3 : Contains p (start + 11)
      ((RAM.assemble (RAM.clearThree c.castSucc x.castSucc y.castSucc) (start + 11) (start + 14)).map pureInstruction ++
        answerCode r (start + 14) continuation) := by
    simpa only [Nat.add_assoc] using hrest2.tail
  have hclear := hrest3.append_left
    (a := (RAM.assemble (RAM.clearThree c.castSucc x.castSucc y.castSucc) (start + 11) (start + 14)).map pureInstruction)
    (b := answerCode r (start + 14) continuation)
  have hanswer := hrest3.append_right
    (a := (RAM.assemble (RAM.clearThree c.castSucc x.castSucc y.castSucc) (start + 11) (start + 14)).map pureInstruction)
    (b := answerCode r (start + 14) continuation)
  simp only [List.length_map, RAM.assemble_length, RAM.clearThree, List.length_cons, List.length_nil,
    Nat.add_assoc] at hanswer
  have hxneq : c.castSucc ≠ x.castSucc := by simpa using hcs.1
  have hyneq : c.castSucc ≠ y.castSucc := by simpa using hcs.2.1
  have hxyneq : x.castSucc ≠ y.castSucc := by simpa using hcs.2.2
  have huRep : Machine.Represents h.heap ((RAM.encodeHeap h).regs u.castSucc) (Machine.Data.unary q.tail.val) := by
    simpa only [RAM.encodeHeap, Fin.lastCases_castSucc, hu] using hr u
  obtain ⟨a, ha, _, hax, ham, haf⟩ := RAM.unaryRegisterCode_steps h.heap (RandomRAM.erase (erase p))
    u.castSucc c.castSucc x.castSucc hxneq start (start + 5) hc1.erase_pure q.tail.val (RAM.encodeHeap h)
    (fun _ _ => rfl) huRep
  have hav : a.regs v.castSucc = (RAM.encodeHeap h).regs v.castSucc :=
    haf _ (by simpa using hvs.1) (by simpa using hvs.2)
  have hvRep : Machine.Represents h.heap (a.regs v.castSucc) (Machine.Data.unary q.head.val) := by
    rw [hav]
    simpa only [RAM.encodeHeap, Fin.lastCases_castSucc, hv] using hr v
  obtain ⟨b, hb, _, hby, hbm, hbf⟩ := RAM.unaryRegisterCode_steps h.heap (RandomRAM.erase (erase p))
    v.castSucc c.castSucc y.castSucc hyneq (start + 5) (start + 10) hc2.erase_pure q.head.val a
    (by intro bank address; rw [ham]; rfl) hvRep
  have hbx : b.regs x.castSucc = q.tail.val := (hbf _ hxneq.symm hxyneq).trans hax
  have hbmem : b.memory = (RAM.encodeHeap h).memory := hbm.trans ham
  have hbframe (i : Fin (R + 1)) (hic : i ≠ c.castSucc) (hix : i ≠ x.castSucc) (hiy : i ≠ y.castSucc) :
      b.regs i = (RAM.encodeHeap h).regs i := (hbf i hic hiy).trans (haf i hic hix)
  let answer : Fin 2 := if oracle q then 1 else 0
  have hdecode : decodeQuery G (b.regs x.castSucc) (b.regs y.castSucc) = some q := by
    rw [hbx, hby]
    exact decodeQuery_query G q
  have hquery : Steps G p oracle tape 1 ⟨⟨start + 10, b⟩, offset, queries⟩
      ⟨⟨start + 11, RandomRAM.writeBit r.castSucc answer b⟩, offset, queries + 1⟩ :=
    Steps.succ (by simp [step, hqcode, hdecode, answer]) (Steps.zero _)
  have hz0 : (RAM.encodeHeap h).regs c.castSucc = 0 := by
    simpa only [RAM.encodeHeap, Fin.lastCases_castSucc] using (hr c).zero_iff.mpr hz.1
  have hz1 : (RAM.encodeHeap h).regs x.castSucc = 0 := by
    simpa only [RAM.encodeHeap, Fin.lastCases_castSucc] using (hr x).zero_iff.mpr hz.2.1
  have hz2 : (RAM.encodeHeap h).regs y.castSucc = 0 := by
    simpa only [RAM.encodeHeap, Fin.lastCases_castSucc] using (hr y).zero_iff.mpr hz.2.2
  have hrestore := RAM.clearThree_restore_bit (RAM.encodeHeap h) b c.castSucc x.castSucc y.castSucc r.castSucc
    hz0 hz1 hz2 (by simpa using hrs) answer hbmem hbframe
  have hclearRun := RAM.assemble_steps (RAM.clearThree c.castSucc x.castSucc y.castSucc)
    (start + 11) (start + 14) (RandomRAM.erase (erase p)) (by simp [RAM.clearThree]) hclear.erase_pure
    (RandomRAM.writeBit r.castSucc answer b)
  rw [hrestore] at hclearRun
  obtain ⟨out, ca, hea, hra, hca⟩ := answerCode_exec G oracle r answer s p (start + 14) continuation
    hanswer h hr tape offset (queries + 1)
  refine ⟨out, (3 * q.tail.val + 3) + (3 * q.head.val + 3) + 1 + 3 + ca, ?_, ?_, by omega⟩
  · exact ((((pure_steps G p oracle ha tape offset queries).trans
      (pure_steps G p oracle hb tape offset queries)).trans hquery).trans
      (pure_steps G p oracle hclearRun tape offset (queries + 1))).trans hea
  · cases hq : oracle q <;> simpa [answer, hq, Machine.Data.bit, Machine.Data.unary] using hra

theorem sourceQueryCode_cost_bound {N : ℕ} {G : Input N} (q : Query G) :
    3 * (q.tail.val + q.head.val) + 16 ≤ 6 * N + 16 := by
  have ht := q.tail.isLt
  have hh := q.head.isLt
  omega

end GeneralizedSorting.QueryRAM
