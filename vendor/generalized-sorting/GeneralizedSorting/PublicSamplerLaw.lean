import GeneralizedSorting.RamPublicSampler
import GeneralizedSorting.BitCountAttained
import GeneralizedSorting.RamWordCost

namespace GeneralizedSorting.RandomRAM

def publicSamplerProgram {N : ℕ} (Q : Finset (Fin N × Fin N)) (p : ℕ) : BitProgram (RAM.Config 27) :=
  program publicSamplerBlock.closed (7 * publicSamplerBudget N p)
    ⟨0, RAM.encodeHeap (Machine.publicSamplerHeap Q p)⟩

theorem publicSamplerProgram_bits {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) : (publicSamplerProgram Q p).bitCount ≤ publicSamplerBits N p := by
  apply BitProgram.bitCount_le_of_run _ _ 0
  intro tape
  have hh := (publicSampler_run_correct Q p tape 0).2.1
  simpa only [publicSamplerProgram, program_run, publicSamplerRun] using hh.le

theorem reverse_publicSampler_law {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) :
    (fairBits (publicSamplerBits N p)).map (fun digits => Machine.Data.list (Machine.rankValues
      ((publicSamplerSpec Q p).run (tapeOfDigits (reverseDigits (publicSamplerBits N p) digits)) 0).1.val)) =
      (publicSamplerSpec Q p).law.map (fun y => Machine.Data.list (Machine.rankValues y.val)) := by
  have hh := congrArg (fun d => d.map (fun y : Extension Q => Machine.Data.list (Machine.rankValues y.val)))
    ((publicSamplerSpec Q p).reverse_fair_tape_law _ (publicSamplerSpec_bits Q p))
  dsimp only at hh
  rw [PMF.map_comp] at hh
  exact hh

theorem publicSamplerProgram_law {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) :
    (publicSamplerProgram Q p).law.map
      (fun result => result.state.readData (N * (N + 1)) (result.state.regs 9)) =
      (publicSamplerSpec Q p).law.map (fun y => Machine.Data.list (Machine.rankValues y.val)) := by
  rw [← BitProgram.fair_tape_law _ _ (publicSamplerProgram_bits Q p), PMF.map_comp]
  calc
    _ = (fairBits (publicSamplerBits N p)).map (fun digits => Machine.Data.list (Machine.rankValues
        ((publicSamplerSpec Q p).run (tapeOfDigits (reverseDigits (publicSamplerBits N p) digits)) 0).1.val)) := by
      congr 1
      funext digits
      simpa only [Function.comp_apply, publicSamplerProgram, program_run, publicSamplerRun, reversedPrefix_digits] using
        publicSampler_run_observe Q p (tapeOfDigits digits) 0
    _ = _ := reverse_publicSampler_law Q p

theorem publicSamplerWord_law {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) :
    (fairBits (publicSamplerBits N p)).map (fun digits =>
      let result := publicSamplerWordRun Q p (tapeOfDigits digits) 0
      result.1.state.readData (N * (N + 1)) (result.1.state.regs 9)) =
      (publicSamplerSpec Q p).law.map (fun y => Machine.Data.list (Machine.rankValues y.val)) := by
  calc
    _ = (fairBits (publicSamplerBits N p)).map (fun digits => Machine.Data.list (Machine.rankValues
        ((publicSamplerSpec Q p).run (tapeOfDigits (reverseDigits (publicSamplerBits N p) digits)) 0).1.val)) := by
      congr 1
      funext digits
      simpa only [reversedPrefix_digits] using publicSampler_word_observe Q p (tapeOfDigits digits) 0
    _ = _ := reverse_publicSampler_law Q p

/-- Polynomial bound under RAM-001's word-weight convention. This does not
claim a physical bit-machine simulation or charge external input packing. -/
theorem publicSampler_weighted_bound {N : ℕ} (Q : Finset (Fin N × Fin N)) (p : ℕ) :
    RAM.weightedInstructionBudget
      (RAM.wordWidth (publicSamplerBlock.compilationBound (Machine.publicSamplerHeap Q p) (publicSamplerBudget N p)))
      (7 * publicSamplerBudget N p) ≤
      7 * publicSamplerPolynomial N p *
        (2 * N ^ 2 + 2 * N + p + 7 * publicSamplerPolynomial N p + publicSamplerBlock.codeSize + 30) := by
  have hh := Machine.publicSamplerHeap_size Q p
  have hp := publicSamplerBudget_polynomial N p
  have hl := Nat.log2_le_self (publicSamplerBlock.compilationBound (Machine.publicSamplerHeap Q p) (publicSamplerBudget N p))
  unfold RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul (Nat.mul_le_mul_left 7 hp)
  dsimp [Block.compilationBound] at hl ⊢
  omega

end GeneralizedSorting.RandomRAM
