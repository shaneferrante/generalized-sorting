import GeneralizedSorting.RandomCompileLabels
import GeneralizedSorting.RandomRamTapeWords

namespace GeneralizedSorting.RandomRAM

def Block.compilationBound {R : ℕ} (code : Block R) (h : Machine.HeapState R) (budget : ℕ) : ℕ :=
  h.heap.length + 1 + 7 * budget + code.codeSize + R + 1

def Block.wordInitial {R : ℕ} (code : Block R) (h : Machine.HeapState R) (budget offset : ℕ) :
    WordConfig (R + 1) (RAM.wordWidth (code.compilationBound h budget)) :=
  (⟨RAM.wordOfNat _ 0, RAM.toWords _ (RAM.encodeHeap h)⟩, offset)

def Block.wordResult {R : ℕ} (code : Block R) (h : Machine.HeapState R) (budget : ℕ)
    (tape : ℕ → Fin 2) (offset : ℕ) : WordConfig (R + 1) (RAM.wordWidth (code.compilationBound h budget)) :=
  wordRun (code.closed.map (Instruction.toWords (RAM.wordWidth (code.compilationBound h budget)))) tape
    (7 * budget) (code.wordInitial h budget offset)

theorem BlockExec.compile_run {R : ℕ} {tape : ℕ → Fin 2} {code : Block R}
    {s t : Machine.Store R} {oa ob cost : ℕ} (he : BlockExec tape code s oa t ob cost)
    (h : Machine.HeapState R) (hr : Machine.StoreRep h s) (budget : ℕ) (hc : cost ≤ budget) :
    ∃ out, run code.closed tape (7 * budget) (⟨0, RAM.encodeHeap h⟩, oa) =
      (⟨code.codeSize, RAM.encodeHeap out⟩, ob) ∧ Machine.StoreRep out t := by
  obtain ⟨out, n, hs, ho, hn⟩ := he.compile code.closed 0 code.codeSize code.closed_contains h hr
  have hstop : step code.closed tape (⟨code.codeSize, RAM.encodeHeap out⟩, ob) = none := by
    simp [step, code.closed_halt, pureNext]
  refine ⟨out, ?_, ho⟩
  have hn' : n ≤ 7 * budget := by omega
  simpa only [Nat.add_sub_of_le hn'] using
    run_add_of_halt code.closed tape n (7 * budget - n) _ _ hs.run hstop

theorem BlockExec.compile_words {R : ℕ} {tape : ℕ → Fin 2} {code : Block R}
    {s t : Machine.Store R} {oa ob cost : ℕ} (he : BlockExec tape code s oa t ob cost)
    (h : Machine.HeapState R) (hr : Machine.StoreRep h s) (hH : h.heap.Bounded)
    (budget : ℕ) (hc : cost ≤ budget) :
    let result := code.wordResult h budget tape oa
    result.1.pc.val = code.codeSize ∧ result.2 = ob ∧
      ∃ out, RAM.WordRep (RAM.encodeHeap out) result.1.state ∧ Machine.StoreRep out t := by
  let w := RAM.wordWidth (code.compilationBound h budget)
  have hw : h.heap.length + 1 + 7 * budget + code.codeSize + R + 1 < 2 ^ w := RAM.wordWidth_fits _
  have hb := RAM.encodeHeap_bounded h s hr hH
  obtain ⟨out, n, hs, ho, hn⟩ := he.compile code.closed 0 code.codeSize code.closed_contains h hr
  have hi : WordConfigRep (⟨0, RAM.encodeHeap h⟩, oa) (code.wordInitial h budget oa) := by
    exact ⟨⟨by simp [Block.wordInitial, RAM.wordOfNat], RAM.toWords_rep w _ _ hb (by omega)⟩, rfl⟩
  obtain ⟨tw, htw, hrep⟩ := hs.words code.closed_label_bound (by omega : code.codeSize < 2 ^ w)
    hb (by omega : h.heap.length + 1 + n < 2 ^ w) (code.wordInitial h budget oa) hi
  have hstop : wordStep (code.closed.map (Instruction.toWords w)) tape tw = none := by
    simp [wordStep, List.getElem?_map, hrep.1.1, code.closed_halt, Instruction.toWords,
      RAM.Instruction.toWords, wordPureNext]
  dsimp only [Block.wordResult]
  rw [htw.run_at_le (7 * budget) (by omega) hstop]
  exact ⟨hrep.1.1, hrep.2, out, hrep.1.2, ho⟩

theorem Block.word_capacity {R : ℕ} (code : Block R) (h : Machine.HeapState R) (budget : ℕ) :
    2 ^ RAM.wordWidth (code.compilationBound h budget) ≤ 2 * (code.compilationBound h budget + 1) :=
  RAM.wordWidth_capacity _

end GeneralizedSorting.RandomRAM
