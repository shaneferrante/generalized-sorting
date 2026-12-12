import GeneralizedSorting.RandomRamTapeLoop
import GeneralizedSorting.RamCompiledRun

namespace GeneralizedSorting.RandomRAM

theorem wordRun_stopped {R w : ℕ} (p : WordProgram R w) (tape : ℕ → Fin 2) (s : WordConfig R w)
    (hs : wordStep p tape s = none) (fuel : ℕ) : wordRun p tape fuel s = s := by
  cases fuel <;> simp [wordRun, hs]

theorem wordRun_add {R w : ℕ} (p : WordProgram R w) (tape : ℕ → Fin 2) (a b : ℕ) (s : WordConfig R w) :
    wordRun p tape (a + b) s = wordRun p tape b (wordRun p tape a s) := by
  induction a generalizing s with
  | zero => simp [wordRun]
  | succ a ih =>
    cases hs : wordStep p tape s with
    | none => simp [wordRun, hs, wordRun_stopped p tape s hs, Nat.succ_add]
    | some t => simpa [wordRun, hs, Nat.succ_add] using ih t

theorem WordSteps.run_at_le {R w n : ℕ} {p : WordProgram R w} {tape : ℕ → Fin 2} {s t : WordConfig R w}
    (h : WordSteps p tape n s t) (fuel : ℕ) (hn : n ≤ fuel) (ht : wordStep p tape t = none) :
    wordRun p tape fuel s = t := by
  have he : fuel = n + (fuel - n) := by omega
  rw [he, wordRun_add, h.run, wordRun_stopped p tape t ht]

def tapeBound (h : Machine.HeapState 4) (B : ℕ) : ℕ := h.heap.length + 9 * B + 22

def tapeWordInitial (w : ℕ) (h : Machine.HeapState 4) (offset : ℕ) : WordConfig 5 w :=
  (⟨RAM.wordOfNat w 0, RAM.toWords w (RAM.encodeHeap h)⟩, offset)

def tapeWordResult (B : ℕ) (h : Machine.HeapState 4) (tape : ℕ → Fin 2) (offset : ℕ) :
    WordConfig 5 (RAM.wordWidth (tapeBound h B)) :=
  wordRun (tapeProgram.map (Instruction.toWords (RAM.wordWidth (tapeBound h B)))) tape (9 * B + 21)
    (tapeWordInitial (RAM.wordWidth (tapeBound h B)) h offset)

theorem tape_word_correct (B : ℕ) (h : Machine.HeapState 4) (s : Machine.Store 4)
    (hr : Machine.StoreRep h s) (hH : h.heap.Bounded) (h0 : s 0 = Machine.Data.unary B)
    (tape : ℕ → Fin 2) (offset : ℕ) :
    let result := tapeWordResult B h tape offset
    result.1.pc.val = 15 ∧ result.2 = offset + B ∧
      ∃ out t, RAM.WordRep (RAM.encodeHeap out) result.1.state ∧ Machine.StoreRep out t ∧
        t 1 = Machine.Data.list (((bitSegment tape offset B).map (fun b => Machine.Data.unary b.val)).reverse) := by
  let w := RAM.wordWidth (tapeBound h B)
  have hw : h.heap.length + 9 * B + 22 < 2 ^ w := RAM.wordWidth_fits (tapeBound h B)
  have hb := RAM.encodeHeap_bounded h s hr hH
  obtain ⟨out, t, cost, hs, hrt, _, ht1, hc⟩ := tape_generate_steps B h s hr h0 tape offset
  have hi : WordConfigRep (⟨0, RAM.encodeHeap h⟩, offset) (tapeWordInitial w h offset) := by
    exact ⟨⟨by simp [tapeWordInitial, RAM.wordOfNat],
      RAM.toWords_rep w _ _ hb (by omega)⟩, rfl⟩
  obtain ⟨tw, htw, hrep⟩ := hs.words tapeProgram_label_bound
    (by omega : 15 < 2 ^ w) hb
    (by omega : h.heap.length + 1 + cost < 2 ^ w)
    (tapeWordInitial w h offset) hi
  have hstop : wordStep (tapeProgram.map (Instruction.toWords w)) tape tw = none := by
    simp [wordStep, hrep.1.1, tapeProgram, Instruction.toWords,
      RAM.Instruction.toWords, wordPureNext]
  dsimp only [tapeWordResult]
  rw [htw.run_at_le (9 * B + 21) hc hstop]
  exact ⟨hrep.1.1, hrep.2, out, t, hrep.1.2, hrt, ht1⟩

theorem tape_word_capacity (h : Machine.HeapState 4) (B : ℕ) :
    2 ^ RAM.wordWidth (tapeBound h B) ≤ 2 * h.heap.length + 18 * B + 46 := by
  have hh := RAM.wordWidth_capacity (tapeBound h B)
  dsimp only [tapeBound] at hh ⊢
  omega

end GeneralizedSorting.RandomRAM
