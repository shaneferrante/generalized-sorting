import GeneralizedSorting.RandomTestList

namespace GeneralizedSorting.RandomRAM

def testListProgram (m R confidence : ℕ) (fallback : Fin m) : BitProgram (List (Fin m)) :=
  (drawBits (Machine.testSampleBits m R confidence)).map (fun digits =>
    ((drawListProgram (testDrawProgram m R fallback) (Machine.testSampleCount R confidence)).run
      (tapeOfDigits (reverseDigits (Machine.testSampleBits m R confidence) digits)) 0).1)

theorem testListProgram_run (m R confidence : ℕ) (fallback : Fin m) (tape : ℕ → Fin 2) (offset : ℕ) :
    (testListProgram m R confidence fallback).run tape offset =
      (((drawListProgram (testDrawProgram m R fallback) (Machine.testSampleCount R confidence)).run
        (reversedPrefix tape offset (Machine.testSampleBits m R confidence)) 0).1,
      offset + Machine.testSampleBits m R confidence) := by
  simp only [testListProgram, BitProgram.run_map, drawBits_run, reversedPrefix]

theorem testListProgram_law (m R confidence : ℕ) (fallback : Fin m) :
    (testListProgram m R confidence fallback).law = (testIndicesProgram m R confidence fallback).law.map List.ofFn := by
  rw [testListProgram, BitProgram.law_map, drawBits_law]
  have hb := (drawListProgram_bits (testDrawProgram m R fallback) (Machine.testSampleCount R confidence)).trans
    (Nat.mul_le_mul_left _ (testDrawProgram_bits m R fallback))
  exact (BitProgram.reverse_fair_tape_law _ (Machine.testSampleBits m R confidence) hb).trans
    (testDrawList_law m R confidence fallback)

theorem testListProgram_bits (m R confidence : ℕ) (fallback : Fin m) :
    (testListProgram m R confidence fallback).bitCount ≤ Machine.testSampleBits m R confidence :=
  ((drawBits _).map_bits_le _).trans (drawBits_count _)

theorem testListProgram_length (m R confidence : ℕ) (fallback : Fin m) (tape : ℕ → Fin 2) (offset : ℕ) :
    ((testListProgram m R confidence fallback).run tape offset).1.length = Machine.testSampleCount R confidence := by
  rw [testListProgram_run]
  exact drawListProgram_run_length _ _ _ _

end GeneralizedSorting.RandomRAM
