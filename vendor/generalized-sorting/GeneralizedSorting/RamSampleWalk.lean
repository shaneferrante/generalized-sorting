import GeneralizedSorting.MachineSampleHeap
import GeneralizedSorting.RamCompiledRun

namespace GeneralizedSorting.RAM
open Machine

def sampleWalkRamWidth {N : ℕ} (Q : Finset (Fin N × Fin N)) (rank : Equiv.Perm (Fin N))
    (trials steps : ℕ) (bits : List (Fin 2)) : ℕ :=
  wordWidth (compilationBound sampleWalkCode (sampleWalkHeap Q rank trials steps bits) (sampleWalkBudget N trials steps))

def sampleWalkRamResult {N : ℕ} (Q : Finset (Fin N × Fin N)) (rank : Equiv.Perm (Fin N))
    (trials steps : ℕ) (bits : List (Fin 2)) : WordConfig 27 (sampleWalkRamWidth Q rank trials steps bits) :=
  wordRun (compiledWordProgram sampleWalkCode (sampleWalkRamWidth Q rank trials steps bits))
    (4 * sampleWalkBudget N trials steps)
    (compiledWordInitial (sampleWalkRamWidth Q rank trials steps bits) (sampleWalkHeap Q rank trials steps bits))

theorem sampleWalkRam_correct {N : ℕ} (Q : Finset (Fin N × Fin N)) (x : Extension Q)
    (hn : 2 ≤ N) (trials steps : ℕ) (tape : ℕ → Fin 2) :
    let B := steps * (trials * rejectionBits (extensionLabelCount N))
    let bits := bitSegment tape 0 B
    (sampleWalkRamResult Q x.val trials steps bits).pc.val = codeSize sampleWalkCode ∧
      ∃ out : HeapState 26, WordRep (encodeHeap out) (sampleWalkRamResult Q x.val trials steps bits).state ∧
        Represents out.heap ((sampleWalkRamResult Q x.val trials steps bits).state.regs (9 : Fin 27)).val
          (Data.list (rankValues ((extensionWalkProgram Q hn trials steps x).run tape 0).1.val)) ∧
        Represents out.heap ((sampleWalkRamResult Q x.val trials steps bits).state.regs (24 : Fin 27)).val
          (tapeData tape ((extensionWalkProgram Q hn trials steps x).run tape 0).2 B []) := by
  dsimp only
  let B := steps * (trials * rejectionBits (extensionLabelCount N))
  let bits := bitSegment tape 0 B
  obtain ⟨out, c, he, hc, ho9, ho24⟩ := sampleWalkCode_exec Q x hn trials steps tape 0 B [] (by omega)
    (sampleWalkInitial Q x.val trials steps bits) rfl rfl rfl rfl
    (by simp [sampleWalkInitial, tapeData, bits]) rfl
  obtain ⟨hp, hout, hw, hr⟩ := compile_budget_word_run he (sampleWalkHeap Q x.val trials steps bits)
    (sampleWalkHeap_rep Q x.val trials steps bits) (sampleWalkHeap_bounded Q x.val trials steps bits)
    (sampleWalkBudget N trials steps) hc
  refine ⟨hp, hout, hw, ?_, ?_⟩
  · have hh := hw.1 (9 : Fin 26).castSucc
    change ((sampleWalkRamResult Q x.val trials steps bits).state.regs (9 : Fin 27)).val = hout.regs 9 at hh
    rw [hh, ← ho9]
    exact hr 9
  · have hh := hw.1 (24 : Fin 26).castSucc
    change ((sampleWalkRamResult Q x.val trials steps bits).state.regs (24 : Fin 27)).val = hout.regs 24 at hh
    rw [hh, ← ho24]
    exact hr 24

theorem sampleWalkRam_instruction_bound (N trials steps : ℕ) : 4 * sampleWalkBudget N trials steps ≤
    4 * (steps * (trials * (120 * N ^ 6 + 112 * N ^ 3 + 59) +
      54 * N ^ 3 + 46 * N ^ 2 + 96 * N + 181) + 3) :=
  Nat.mul_le_mul_left 4 (sampleWalkBudget_polynomial N trials steps)

theorem sampleWalk_input_bits_bound (N trials steps : ℕ) :
    steps * (trials * rejectionBits (extensionLabelCount N)) ≤ 2 * steps * trials * N ^ 3 := by
  have hb := (rejectionBits_le (extensionLabelCount N)).trans (extensionLabelCount_le N)
  have hh := Nat.mul_le_mul_left steps (Nat.mul_le_mul_left trials hb)
  convert hh using 1
  ring

def sampleWalkCompilationBudget (N trials steps B : ℕ) : ℕ :=
  3 * N ^ 2 + 3 * N + trials + steps + 2 * B + 1 +
    4 * (steps * (trials * (120 * N ^ 6 + 112 * N ^ 3 + 59) +
      54 * N ^ 3 + 46 * N ^ 2 + 96 * N + 181) + 3) + codeSize sampleWalkCode + 27

theorem sampleWalkRam_compilation_bound {N : ℕ} (Q : Finset (Fin N × Fin N))
    (rank : Equiv.Perm (Fin N)) (trials steps : ℕ) (bits : List (Fin 2)) :
    compilationBound sampleWalkCode (sampleWalkHeap Q rank trials steps bits) (sampleWalkBudget N trials steps) ≤
      sampleWalkCompilationBudget N trials steps bits.length := by
  have hh := sampleWalkHeap_size Q rank trials steps bits
  have hb := sampleWalkRam_instruction_bound N trials steps
  dsimp [compilationBound, sampleWalkCompilationBudget]
  omega

theorem sampleWalkRam_capacity_bound {N : ℕ} (Q : Finset (Fin N × Fin N))
    (rank : Equiv.Perm (Fin N)) (trials steps : ℕ) (bits : List (Fin 2)) :
    2 ^ sampleWalkRamWidth Q rank trials steps bits ≤
      2 * (sampleWalkCompilationBudget N trials steps bits.length + 1) := by
  have hh := wordWidth_capacity (compilationBound sampleWalkCode (sampleWalkHeap Q rank trials steps bits) (sampleWalkBudget N trials steps))
  have hb := sampleWalkRam_compilation_bound Q rank trials steps bits
  dsimp [sampleWalkRamWidth]
  omega

end GeneralizedSorting.RAM
