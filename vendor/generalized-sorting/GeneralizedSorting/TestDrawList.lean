import GeneralizedSorting.PaddedPublicSampler
import GeneralizedSorting.TestSampling

namespace GeneralizedSorting.RandomRAM

theorem drawListProgram_run_succ {α : Type*} (p : BitProgram α) (count : ℕ)
    (tape : ℕ → Fin 2) (offset : ℕ) :
    (drawListProgram p (count + 1)).run tape offset =
      let first := p.run tape offset
      let rest := (drawListProgram p count).run tape first.2
      (first.1 :: rest.1, rest.2) := by
  simp [drawListProgram, BitProgram.run_bind, BitProgram.run_map]

theorem drawListProgram_run_length {α : Type*} (p : BitProgram α) (count : ℕ)
    (tape : ℕ → Fin 2) (offset : ℕ) : ((drawListProgram p count).run tape offset).1.length = count := by
  induction count generalizing offset with
  | zero => rfl
  | succ count ih => simp only [drawListProgram_run_succ, List.length_cons, ih]

theorem testDrawProgram_bits (m R : ℕ) (fallback : Fin m) :
    (testDrawProgram m R fallback).bitCount ≤ Nat.clog 2 R * rejectionBits m :=
  ((boundedUniformProgram m (Nat.clog 2 R)).map_bits_le _).trans (boundedUniformProgram_bits _ _)

theorem testDrawProgram_offset_bound (m R : ℕ) (fallback : Fin m) (tape : ℕ → Fin 2) (offset : ℕ) :
    ((testDrawProgram m R fallback).run tape offset).2 ≤ offset + Nat.clog 2 R * rejectionBits m :=
  ((testDrawProgram m R fallback).run_bits_le tape offset).2.trans
    (Nat.add_le_add_left (testDrawProgram_bits m R fallback) offset)

theorem testDrawList_law (m R confidence : ℕ) (fallback : Fin m) :
    (drawListProgram (testDrawProgram m R fallback) (R * Nat.clog 2 confidence)).law =
      (testIndicesProgram m R confidence fallback).law.map List.ofFn := by
  rw [drawListProgram_law, testIndicesProgram, sampleVectorProgram_law]

end GeneralizedSorting.RandomRAM
