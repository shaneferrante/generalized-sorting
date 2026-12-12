import GeneralizedSorting.QueryCompileLabels
import GeneralizedSorting.QueryRunPadding

namespace GeneralizedSorting.QueryRAM

def Block.compilationBound {R : ℕ} (code : Block R) (h : Machine.HeapState R) (budget : ℕ) : ℕ :=
  h.heap.length + 1 + 8 * budget + code.codeSize + R + 1

def Block.wordInitial {R : ℕ} (code : Block R) (h : Machine.HeapState R) (budget offset queries : ℕ) :
    WordConfig (R + 1) (RAM.wordWidth (code.compilationBound h budget)) :=
  ⟨⟨RAM.wordOfNat _ 0, RAM.toWords _ (RAM.encodeHeap h)⟩, offset, queries⟩

def Block.wordResult {N R : ℕ} (G : Input N) [DecidableRel G.Adj] (code : Block R)
    (c x y : Fin R) (h : Machine.HeapState R) (budget : ℕ) (oracle : Query G → Bool)
    (tape : ℕ → Fin 2) (offset queries : ℕ) :
    WordConfig (R + 1) (RAM.wordWidth (code.compilationBound h budget)) :=
  wordRun G ((code.closed c x y).map (Instruction.toWords (RAM.wordWidth (code.compilationBound h budget))))
    oracle tape (8 * budget) (code.wordInitial h budget offset queries)

theorem BlockExec.compile_run {N R : ℕ} {G : Input N} [DecidableRel G.Adj]
    {oracle : Query G → Bool} {tape : ℕ → Fin 2} {c x y : Fin R} {code : Block R}
    {s t : Machine.Store R} {oa ob qa qb cost : ℕ}
    (he : BlockExec G oracle tape c x y code s oa qa t ob qb cost)
    (hcs : c ≠ x ∧ c ≠ y ∧ x ≠ y)
    (h : Machine.HeapState R) (hr : Machine.StoreRep h s) (budget : ℕ) (hc : cost ≤ budget) :
    ∃ out, run G (code.closed c x y) oracle tape (8 * budget) ⟨⟨0, RAM.encodeHeap h⟩, oa, qa⟩ =
      ⟨⟨code.codeSize, RAM.encodeHeap out⟩, ob, qb⟩ ∧ Machine.StoreRep out t := by
  obtain ⟨out, n, hs, ho, hn⟩ := he.compile hcs (code.closed c x y) 0 code.codeSize
    (code.closed_contains c x y) h hr
  have hstop : step G (code.closed c x y) oracle tape ⟨⟨code.codeSize, RAM.encodeHeap out⟩, ob, qb⟩ = none := by
    simp [step, code.closed_halt, RandomRAM.pureNext]
  exact ⟨out, hs.run_at_le (8 * budget) (by omega) hstop, ho⟩

theorem BlockExec.compile_words {N R : ℕ} {G : Input N} [DecidableRel G.Adj]
    {oracle : Query G → Bool} {tape : ℕ → Fin 2} {c x y : Fin R} {code : Block R}
    {s t : Machine.Store R} {oa ob qa qb cost : ℕ}
    (he : BlockExec G oracle tape c x y code s oa qa t ob qb cost)
    (hcs : c ≠ x ∧ c ≠ y ∧ x ≠ y)
    (h : Machine.HeapState R) (hr : Machine.StoreRep h s) (hH : h.heap.Bounded)
    (budget : ℕ) (hc : cost ≤ budget) :
    let result := Block.wordResult G code c x y h budget oracle tape oa qa
    result.value.pc.val = code.codeSize ∧ result.nextBit = ob ∧ result.queries = qb ∧
      ∃ out, RAM.WordRep (RAM.encodeHeap out) result.value.state ∧ Machine.StoreRep out t := by
  let w := RAM.wordWidth (code.compilationBound h budget)
  have hw : h.heap.length + 1 + 8 * budget + code.codeSize + R + 1 < 2 ^ w := RAM.wordWidth_fits _
  have hb := RAM.encodeHeap_bounded h s hr hH
  obtain ⟨out, n, hs, ho, hn⟩ := he.compile hcs (code.closed c x y) 0 code.codeSize
    (code.closed_contains c x y) h hr
  have hi : WordConfigRep ⟨⟨0, RAM.encodeHeap h⟩, oa, qa⟩ (code.wordInitial h budget oa qa) := by
    exact ⟨⟨by simp [Block.wordInitial, RAM.wordOfNat], RAM.toWords_rep w _ _ hb (by omega)⟩, rfl, rfl⟩
  obtain ⟨tw, htw, hrep⟩ := hs.words (code.closed_label_bound c x y) (by omega : code.codeSize < 2 ^ w)
    hb (by omega : h.heap.length + 1 + n < 2 ^ w) (code.wordInitial h budget oa qa) hi
  have hstop : wordStep G ((code.closed c x y).map (Instruction.toWords w)) oracle tape tw = none := by
    simp [wordStep, List.getElem?_map, hrep.1.1, code.closed_halt, Instruction.toWords,
      RandomRAM.Instruction.toWords, RAM.Instruction.toWords, RandomRAM.wordPureNext]
  dsimp only [Block.wordResult]
  rw [htw.run_at_le (8 * budget) (by omega) hstop]
  exact ⟨hrep.1.1, hrep.2.1, hrep.2.2, out, hrep.1.2, ho⟩

theorem Block.word_capacity {R : ℕ} (code : Block R) (h : Machine.HeapState R) (budget : ℕ) :
    2 ^ RAM.wordWidth (code.compilationBound h budget) ≤ 2 * (code.compilationBound h budget + 1) :=
  RAM.wordWidth_capacity _

end GeneralizedSorting.QueryRAM
