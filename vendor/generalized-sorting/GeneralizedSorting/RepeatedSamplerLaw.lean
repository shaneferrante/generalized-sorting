import GeneralizedSorting.RamRepeatedSampler
import GeneralizedSorting.BitCountAttained
import GeneralizedSorting.RamWordCost

namespace GeneralizedSorting.RandomRAM

def repeatedSamplerProgram (N p count : ℕ) (h : Machine.HeapState 30) : BitProgram (RAM.Config 31) :=
  program repeatedSamplerBlock.closed (7 * repeatedSamplerBudget N p count) ⟨0, RAM.encodeHeap h⟩

theorem repeatedSamplerProgram_bits {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p count : ℕ) (s : Machine.Store 30) (hi : RepeatedSamplerInput Q p count s)
    (h : Machine.HeapState 30) (hr : Machine.StoreRep h s) :
    (repeatedSamplerProgram N p count h).bitCount ≤ count * publicSamplerBits N p := by
  apply BitProgram.bitCount_le_of_run _ _ 0
  intro tape
  have hh := (repeatedSampler_run_correct Q p count s hi h hr tape 0).2.1
  simpa only [repeatedSamplerProgram, program_run, repeatedSamplerRun] using hh.le

theorem publicSampleList_law {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p count : ℕ) :
    (fairBits (count * publicSamplerBits N p)).map (fun digits =>
      sampleListData (publicSampleList Q p (tapeOfDigits digits) count 0)) =
      (sampleVector (publicSamplerSpec Q p).law count).map (fun ys => sampleListData (List.ofFn ys)) := by
  have hb := (drawListProgram_bits (paddedSamplerProgram Q p) count).trans
    (Nat.mul_le_mul_left count (paddedSamplerProgram_bits Q p))
  have hh := congrArg (fun d => d.map sampleListData)
    ((drawListProgram (paddedSamplerProgram Q p) count).fair_tape_law _ hb)
  dsimp only at hh
  rw [PMF.map_comp, drawListProgram_law, paddedSamplerProgram_law, PMF.map_comp] at hh
  simpa only [Function.comp_apply, drawListProgram_padded_run] using hh

/-- The actual machine output has the product sample law. Independence is
derived from sequential fresh coins, rather than supplied as a hypothesis. -/
theorem repeatedSamplerProgram_law {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p count : ℕ) (s : Machine.Store 30) (hi : RepeatedSamplerInput Q p count s)
    (h : Machine.HeapState 30) (hr : Machine.StoreRep h s) :
    (repeatedSamplerProgram N p count h).law.map
      (fun result => result.state.readData (count * (N * (N + 1) + 1)) (result.state.regs 27)) =
      (sampleVector (publicSamplerSpec Q p).law count).map (fun ys => sampleListData (List.ofFn ys)) := by
  rw [← BitProgram.fair_tape_law _ _ (repeatedSamplerProgram_bits Q p count s hi h hr), PMF.map_comp]
  calc
    _ = (fairBits (count * publicSamplerBits N p)).map (fun digits =>
        sampleListData (publicSampleList Q p (tapeOfDigits digits) count 0)) := by
      congr 1
      funext digits
      simpa only [Function.comp_apply, repeatedSamplerProgram, program_run, repeatedSamplerRun] using
        repeatedSampler_run_observe Q p count s hi h hr (tapeOfDigits digits) 0
    _ = _ := publicSampleList_law Q p count

theorem repeatedSamplerWord_law {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p count : ℕ) (s : Machine.Store 30) (hi : RepeatedSamplerInput Q p count s)
    (h : Machine.HeapState 30) (hr : Machine.StoreRep h s) (hH : h.heap.Bounded) :
    (fairBits (count * publicSamplerBits N p)).map (fun digits =>
      let result := repeatedSamplerBlock.wordResult h (repeatedSamplerBudget N p count) (tapeOfDigits digits) 0
      result.1.state.readData (count * (N * (N + 1) + 1)) (result.1.state.regs 27)) =
      (sampleVector (publicSamplerSpec Q p).law count).map (fun ys => sampleListData (List.ofFn ys)) := by
  calc
    _ = (fairBits (count * publicSamplerBits N p)).map (fun digits =>
        sampleListData (publicSampleList Q p (tapeOfDigits digits) count 0)) := by
      congr 1
      funext digits
      exact repeatedSampler_word_observe Q p count s hi h hr hH (tapeOfDigits digits) 0
    _ = _ := publicSampleList_law Q p count

theorem repeatedSampler_instruction_bound (N p count : ℕ) :
    7 * repeatedSamplerBudget N p count ≤ 7 * repeatedSamplerPolynomial N p count :=
  Nat.mul_le_mul_left 7 (repeatedSamplerBudget_polynomial N p count)

theorem repeatedSampler_capacity_bound (N p count : ℕ) (h : Machine.HeapState 30) :
    2 ^ RAM.wordWidth (repeatedSamplerBlock.compilationBound h (repeatedSamplerBudget N p count)) ≤
      2 * (h.heap.length + 7 * repeatedSamplerPolynomial N p count + repeatedSamplerBlock.codeSize + 33) := by
  have hc := repeatedSamplerBlock.word_capacity h (repeatedSamplerBudget N p count)
  have hp := repeatedSamplerBudget_polynomial N p count
  dsimp only [Block.compilationBound] at hc ⊢
  omega

theorem repeatedSampler_weighted_bound (N p count : ℕ) (h : Machine.HeapState 30) :
    RAM.weightedInstructionBudget
      (RAM.wordWidth (repeatedSamplerBlock.compilationBound h (repeatedSamplerBudget N p count)))
      (7 * repeatedSamplerBudget N p count) ≤
      7 * repeatedSamplerPolynomial N p count *
        (h.heap.length + 7 * repeatedSamplerPolynomial N p count + repeatedSamplerBlock.codeSize + 34) := by
  have hp := repeatedSamplerBudget_polynomial N p count
  have hl := Nat.log2_le_self (repeatedSamplerBlock.compilationBound h (repeatedSamplerBudget N p count))
  unfold RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul (Nat.mul_le_mul_left 7 hp)
  dsimp [Block.compilationBound] at hl ⊢
  omega

end GeneralizedSorting.RandomRAM
