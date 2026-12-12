import GeneralizedSorting.PublicSamplerSemantics
import GeneralizedSorting.MachinePublicSamplerHeap
import GeneralizedSorting.RamReadData

namespace GeneralizedSorting.RandomRAM

def publicSamplerRun {N : ℕ} (Q : Finset (Fin N × Fin N)) (p : ℕ)
    (tape : ℕ → Fin 2) (offset : ℕ) : Config 27 :=
  run publicSamplerBlock.closed tape (7 * publicSamplerBudget N p)
    (⟨0, RAM.encodeHeap (Machine.publicSamplerHeap Q p)⟩, offset)

theorem publicSampler_run_correct {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) (tape : ℕ → Fin 2) (offset : ℕ) :
    let result := publicSamplerRun Q p tape offset
    result.1.pc = publicSamplerBlock.codeSize ∧ result.2 = offset + publicSamplerBits N p ∧
      ∃ out t, result.1.state = RAM.encodeHeap out ∧ Machine.StoreRep out t ∧
        t 9 = Machine.Data.list (Machine.rankValues
          ((publicSamplerSpec Q p).run (reversedPrefix tape offset (publicSamplerBits N p)) 0).1.val) := by
  obtain ⟨t, c, he, hc, ho⟩ := publicSamplerBlock_total Q p (Machine.publicSamplerInitial Q p)
    rfl rfl rfl tape offset
  obtain ⟨out, hr, hrt⟩ := he.compile_run (Machine.publicSamplerHeap Q p)
    (Machine.publicSamplerHeap_rep Q p) (publicSamplerBudget N p) hc
  dsimp only [publicSamplerRun]
  rw [hr]
  exact ⟨rfl, rfl, out, t, rfl, hrt, ho⟩

def publicSamplerWordRun {N : ℕ} (Q : Finset (Fin N × Fin N)) (p : ℕ)
    (tape : ℕ → Fin 2) (offset : ℕ) :=
  publicSamplerBlock.wordResult (Machine.publicSamplerHeap Q p) (publicSamplerBudget N p) tape offset

theorem publicSampler_word_correct {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) (tape : ℕ → Fin 2) (offset : ℕ) :
    let result := publicSamplerWordRun Q p tape offset
    result.1.pc.val = publicSamplerBlock.codeSize ∧ result.2 = offset + publicSamplerBits N p ∧
      ∃ out t, RAM.WordRep (RAM.encodeHeap out) result.1.state ∧ Machine.StoreRep out t ∧
        t 9 = Machine.Data.list (Machine.rankValues
          ((publicSamplerSpec Q p).run (reversedPrefix tape offset (publicSamplerBits N p)) 0).1.val) := by
  obtain ⟨t, c, he, hc, ho⟩ := publicSamplerBlock_total Q p (Machine.publicSamplerInitial Q p)
    rfl rfl rfl tape offset
  obtain ⟨hp, hoff, out, hw, hrt⟩ := he.compile_words (Machine.publicSamplerHeap Q p)
    (Machine.publicSamplerHeap_rep Q p) (Machine.publicSamplerHeap_bounded Q p) (publicSamplerBudget N p) hc
  exact ⟨hp, hoff, out, t, hw, hrt, ho⟩

theorem publicSampler_run_observe {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) (tape : ℕ → Fin 2) (offset : ℕ) :
    let result := publicSamplerRun Q p tape offset
    result.1.state.readData (N * (N + 1)) (result.1.state.regs 9) =
      Machine.Data.list (Machine.rankValues
        ((publicSamplerSpec Q p).run (reversedPrefix tape offset (publicSamplerBits N p)) 0).1.val) := by
  obtain ⟨_, _, out, t, hr, hrt, ho⟩ := publicSampler_run_correct Q p tape offset
  dsimp only
  rw [hr]
  have hb : (t 9).nodes ≤ N * (N + 1) := ho ▸ Machine.rankValues_nodes _
  exact (RAM.storeRep_readData out t hrt 9 (N * (N + 1)) hb).trans ho

theorem publicSampler_word_observe {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) (tape : ℕ → Fin 2) (offset : ℕ) :
    let result := publicSamplerWordRun Q p tape offset
    result.1.state.readData (N * (N + 1)) (result.1.state.regs 9) =
      Machine.Data.list (Machine.rankValues
        ((publicSamplerSpec Q p).run (reversedPrefix tape offset (publicSamplerBits N p)) 0).1.val) := by
  obtain ⟨_, _, out, t, hw, hrt, ho⟩ := publicSampler_word_correct Q p tape offset
  dsimp only
  rw [RAM.WordRep.readData _ _ hw, hw.1]
  have hb : (t 9).nodes ≤ N * (N + 1) := ho ▸ Machine.rankValues_nodes _
  exact (RAM.storeRep_readData out t hrt 9 (N * (N + 1)) hb).trans ho

theorem publicSampler_instruction_bound (N p : ℕ) :
    7 * publicSamplerBudget N p ≤ 7 * publicSamplerPolynomial N p :=
  Nat.mul_le_mul_left 7 (publicSamplerBudget_polynomial N p)

theorem publicSampler_capacity_bound {N : ℕ} (Q : Finset (Fin N × Fin N)) (p : ℕ) :
    2 ^ RAM.wordWidth (publicSamplerBlock.compilationBound (Machine.publicSamplerHeap Q p) (publicSamplerBudget N p)) ≤
      2 * (2 * N ^ 2 + 2 * N + p + 7 * publicSamplerPolynomial N p + publicSamplerBlock.codeSize + 29) := by
  have hh := Machine.publicSamplerHeap_size Q p
  have hc := publicSamplerBlock.word_capacity (Machine.publicSamplerHeap Q p) (publicSamplerBudget N p)
  have hp := publicSamplerBudget_polynomial N p
  dsimp only [Block.compilationBound] at hc ⊢
  omega

end GeneralizedSorting.RandomRAM
