import GeneralizedSorting.RepeatedSampler
import GeneralizedSorting.RamPublicSampler

namespace GeneralizedSorting.RandomRAM

def sampleListData {N : ℕ} {Q : Finset (Fin N × Fin N)} (xs : List (Extension Q)) : Machine.Data :=
  .list (xs.map sampleRankData)

theorem sampleListData_nodes {N : ℕ} {Q : Finset (Fin N × Fin N)} (xs : List (Extension Q)) :
    (sampleListData xs).nodes ≤ xs.length * (N * (N + 1) + 1) :=
  Machine.list_nodes_bound xs sampleRankData _ (fun x _ => Machine.rankValues_nodes x.val)

/-- These are the represented inputs at the caller's existing heap. No rank,
coin sequence, independent sample or sampling result is supplied. -/
def RepeatedSamplerInput {N : ℕ} (Q : Finset (Fin N × Fin N)) (p count : ℕ)
    (s : Machine.Store 30) : Prop :=
  s 19 = Machine.columnsData (Machine.directedColumns Q) ∧ s 22 = Machine.Data.unary N ∧
    s 28 = Machine.Data.unary count ∧ s 29 = Machine.Data.unary p

def repeatedSamplerRun (N p count : ℕ) (h : Machine.HeapState 30)
    (tape : ℕ → Fin 2) (offset : ℕ) : Config 31 :=
  run repeatedSamplerBlock.closed tape (7 * repeatedSamplerBudget N p count)
    (⟨0, RAM.encodeHeap h⟩, offset)

theorem repeatedSampler_run_correct {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p count : ℕ) (s : Machine.Store 30) (hi : RepeatedSamplerInput Q p count s)
    (h : Machine.HeapState 30) (hr : Machine.StoreRep h s) (tape : ℕ → Fin 2) (offset : ℕ) :
    let result := repeatedSamplerRun N p count h tape offset
    result.1.pc = repeatedSamplerBlock.codeSize ∧ result.2 = offset + count * publicSamplerBits N p ∧
      ∃ out t, result.1.state = RAM.encodeHeap out ∧ Machine.StoreRep out t ∧
        t 27 = sampleListData (publicSampleList Q p tape count offset) := by
  obtain ⟨t, c, he, hc, ho⟩ := repeatedSamplerBlock_exec Q p count s hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 tape offset
  obtain ⟨out, hout, hrt⟩ := he.compile_run h hr (repeatedSamplerBudget N p count) hc
  dsimp only [repeatedSamplerRun]
  rw [hout]
  exact ⟨rfl, rfl, out, t, rfl, hrt, ho⟩

theorem repeatedSampler_word_correct {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p count : ℕ) (s : Machine.Store 30) (hi : RepeatedSamplerInput Q p count s)
    (h : Machine.HeapState 30) (hr : Machine.StoreRep h s) (hH : h.heap.Bounded)
    (tape : ℕ → Fin 2) (offset : ℕ) :
    let result := repeatedSamplerBlock.wordResult h (repeatedSamplerBudget N p count) tape offset
    result.1.pc.val = repeatedSamplerBlock.codeSize ∧ result.2 = offset + count * publicSamplerBits N p ∧
      ∃ out t, RAM.WordRep (RAM.encodeHeap out) result.1.state ∧ Machine.StoreRep out t ∧
        t 27 = sampleListData (publicSampleList Q p tape count offset) := by
  obtain ⟨t, c, he, hc, ho⟩ := repeatedSamplerBlock_exec Q p count s hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 tape offset
  obtain ⟨hp, hoff, out, hw, hrt⟩ := he.compile_words h hr hH (repeatedSamplerBudget N p count) hc
  exact ⟨hp, hoff, out, t, hw, hrt, ho⟩

theorem repeatedSampler_run_observe {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p count : ℕ) (s : Machine.Store 30) (hi : RepeatedSamplerInput Q p count s)
    (h : Machine.HeapState 30) (hr : Machine.StoreRep h s) (tape : ℕ → Fin 2) (offset : ℕ) :
    let result := repeatedSamplerRun N p count h tape offset
    result.1.state.readData (count * (N * (N + 1) + 1)) (result.1.state.regs 27) =
      sampleListData (publicSampleList Q p tape count offset) := by
  obtain ⟨_, _, out, t, hout, hrt, ho⟩ := repeatedSampler_run_correct Q p count s hi h hr tape offset
  dsimp only
  rw [hout]
  have hb : (t 27).nodes ≤ count * (N * (N + 1) + 1) := by
    rw [ho]
    simpa only [publicSampleList_length] using sampleListData_nodes (publicSampleList Q p tape count offset)
  exact (RAM.storeRep_readData out t hrt 27 _ hb).trans ho

theorem repeatedSampler_word_observe {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p count : ℕ) (s : Machine.Store 30) (hi : RepeatedSamplerInput Q p count s)
    (h : Machine.HeapState 30) (hr : Machine.StoreRep h s) (hH : h.heap.Bounded)
    (tape : ℕ → Fin 2) (offset : ℕ) :
    let result := repeatedSamplerBlock.wordResult h (repeatedSamplerBudget N p count) tape offset
    result.1.state.readData (count * (N * (N + 1) + 1)) (result.1.state.regs 27) =
      sampleListData (publicSampleList Q p tape count offset) := by
  obtain ⟨_, _, out, t, hw, hrt, ho⟩ := repeatedSampler_word_correct Q p count s hi h hr hH tape offset
  dsimp only
  rw [RAM.WordRep.readData _ _ hw, hw.1]
  have hb : (t 27).nodes ≤ count * (N * (N + 1) + 1) := by
    rw [ho]
    simpa only [publicSampleList_length] using sampleListData_nodes (publicSampleList Q p tape count offset)
  exact (RAM.storeRep_readData out t hrt 27 _ hb).trans ho

end GeneralizedSorting.RandomRAM
