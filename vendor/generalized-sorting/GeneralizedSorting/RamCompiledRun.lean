import GeneralizedSorting.RamWordExecution

namespace GeneralizedSorting.RAM

def wordWidth (B : ℕ) : ℕ := B.log2 + 1

theorem wordWidth_fits (B : ℕ) : B < 2 ^ wordWidth B := Nat.lt_log2_self

theorem wordWidth_capacity (B : ℕ) : 2 ^ wordWidth B ≤ 2 * (B + 1) := by
  by_cases hB : B = 0
  · subst B; decide
  · have hh := Nat.log2_self_le hB
    rw [wordWidth, Nat.pow_succ]
    omega

theorem wordRun_stopped {R w : ℕ} (p : WordProgram R w) (s : WordConfig R w)
    (hs : wordStep p s = none) (fuel : ℕ) : wordRun p fuel s = s := by
  cases fuel <;> simp [wordRun, hs]

theorem wordRun_add {R w : ℕ} (p : WordProgram R w) (a b : ℕ) (s : WordConfig R w) :
    wordRun p (a + b) s = wordRun p b (wordRun p a s) := by
  induction a generalizing s with
  | zero => simp [wordRun]
  | succ a ih =>
    cases hs : wordStep p s with
    | none => simp [wordRun, hs, wordRun_stopped p s hs, Nat.succ_add]
    | some t => simpa [wordRun, hs, Nat.succ_add] using ih t

theorem WordSteps.run_at_le {R w n : ℕ} {p : WordProgram R w} {s t : WordConfig R w}
    (h : WordSteps p n s t) (fuel : ℕ) (hn : n ≤ fuel) (ht : wordStep p t = none) :
    wordRun p fuel s = t := by
  have he : fuel = n + (fuel - n) := by omega
  rw [he, wordRun_add, h.run, wordRun_stopped p t ht]

def compiledWordProgram {R : ℕ} (code : Machine.Code R) (w : ℕ) : WordProgram (R + 1) w :=
  (closedProgram code).map (Instruction.toWords w)

def compiledWordInitial {R : ℕ} (w : ℕ) (h : Machine.HeapState R) : WordConfig (R + 1) w :=
  ⟨wordOfNat w 0, toWords w (encodeHeap h)⟩

theorem compile_word_steps {R w : ℕ} {code : Machine.Code R} {s t : Machine.Store R} {cost : ℕ}
    (he : Machine.Exec code s t cost) (h : Machine.HeapState R) (hr : Machine.StoreRep h s)
    (hH : h.heap.Bounded) (hword : h.heap.length + 1 + 4 * cost < 2 ^ w)
    (hcode : codeSize code < 2 ^ w) :
    ∃ out n tw, n ≤ 4 * cost ∧
      WordSteps (compiledWordProgram code w) n (compiledWordInitial w h) tw ∧
      tw.pc.val = codeSize code ∧ WordRep (encodeHeap out) tw.state ∧ Machine.StoreRep out t := by
  obtain ⟨out, n, hs, ho, hn⟩ := compile_exec he (closedProgram code) 0 (codeSize code)
    (closedProgram_contains code) h hr
  have hb := encodeHeap_bounded h s hr hH
  have hinit : WordConfigRep (⟨0, encodeHeap h⟩ : Config (R + 1)) (compiledWordInitial w h) := by
    exact ⟨wordOfNat_val _ _ (by positivity), toWords_rep w _ _ hb (by omega)⟩
  obtain ⟨tw, ht, htr⟩ := hs.words (closedProgram_label_bound code) hcode hb
    (by omega) (compiledWordInitial w h) hinit
  exact ⟨out, n, tw, hn, ht, htr.1, htr.2, ho⟩

theorem compile_word_run {R w : ℕ} {code : Machine.Code R} {s t : Machine.Store R} {cost : ℕ}
    (he : Machine.Exec code s t cost) (h : Machine.HeapState R) (hr : Machine.StoreRep h s)
    (hH : h.heap.Bounded) (hword : h.heap.length + 1 + 4 * cost < 2 ^ w)
    (hcode : codeSize code < 2 ^ w) :
    let result := wordRun (compiledWordProgram code w) (4 * cost) (compiledWordInitial w h)
    result.pc.val = codeSize code ∧
      ∃ out, WordRep (encodeHeap out) result.state ∧ Machine.StoreRep out t := by
  obtain ⟨out, n, tw, hn, hs, hp, hrw, hout⟩ := compile_word_steps he h hr hH hword hcode
  have hstop : wordStep (compiledWordProgram code w) tw = none := by
    simp [wordStep, compiledWordProgram, List.getElem?_map, hp, closedProgram_halt, Instruction.toWords]
  rw [hs.run_at_le (4 * cost) hn hstop]
  exact ⟨hp, out, hrw, hout⟩

/-- A logarithmic word width sufficient for every source execution with the
stated transition budget. Includes instruction addresses and register indices. -/
def compilationBound {R : ℕ} (code : Machine.Code R) (h : Machine.HeapState R) (cost : ℕ) : ℕ :=
  h.heap.length + 1 + 4 * cost + codeSize code + R + 1

theorem compile_bounded_word_run {R : ℕ} {code : Machine.Code R} {s t : Machine.Store R} {cost : ℕ}
    (he : Machine.Exec code s t cost) (h : Machine.HeapState R) (hr : Machine.StoreRep h s)
    (hH : h.heap.Bounded) :
    let w := wordWidth (compilationBound code h cost)
    let result := wordRun (compiledWordProgram code w) (4 * cost) (compiledWordInitial w h)
    result.pc.val = codeSize code ∧
      ∃ out, WordRep (encodeHeap out) result.state ∧ Machine.StoreRep out t := by
  have hb := wordWidth_fits (compilationBound code h cost)
  apply compile_word_run he h hr hH
  · exact (show h.heap.length + 1 + 4 * cost ≤ compilationBound code h cost by
      dsimp [compilationBound]; omega).trans_lt hb
  · exact (show codeSize code ≤ compilationBound code h cost by
      dsimp [compilationBound]; omega).trans_lt hb

/-- The width and fuel depend on a supplied upper budget, not the actual
execution length. This supports uniform compilation across input branches. -/
theorem compile_budget_word_run {R : ℕ} {code : Machine.Code R} {s t : Machine.Store R} {cost : ℕ}
    (he : Machine.Exec code s t cost) (h : Machine.HeapState R) (hr : Machine.StoreRep h s)
    (hH : h.heap.Bounded) (budget : ℕ) (hcost : cost ≤ budget) :
    let w := wordWidth (compilationBound code h budget)
    let result := wordRun (compiledWordProgram code w) (4 * budget) (compiledWordInitial w h)
    result.pc.val = codeSize code ∧
      ∃ out, WordRep (encodeHeap out) result.state ∧ Machine.StoreRep out t := by
  let w := wordWidth (compilationBound code h budget)
  have hb := wordWidth_fits (compilationBound code h budget)
  have hword : h.heap.length + 1 + 4 * cost < 2 ^ w :=
    (show h.heap.length + 1 + 4 * cost ≤ compilationBound code h budget by
      dsimp [compilationBound]; omega).trans_lt hb
  have hcode : codeSize code < 2 ^ w :=
    (show codeSize code ≤ compilationBound code h budget by
      dsimp [compilationBound]; omega).trans_lt hb
  obtain ⟨out, n, tw, hn, hs, hp, hrw, hout⟩ := compile_word_steps he h hr hH hword hcode
  have hstop : wordStep (compiledWordProgram code w) tw = none := by
    simp [wordStep, compiledWordProgram, List.getElem?_map, hp, closedProgram_halt, Instruction.toWords]
  change (wordRun (compiledWordProgram code w) (4 * budget) (compiledWordInitial w h)).pc.val = codeSize code ∧
    ∃ out, WordRep (encodeHeap out)
      (wordRun (compiledWordProgram code w) (4 * budget) (compiledWordInitial w h)).state ∧ Machine.StoreRep out t
  rw [hs.run_at_le (4 * budget) (by omega) hstop]
  exact ⟨hp, out, hrw, hout⟩

end GeneralizedSorting.RAM
