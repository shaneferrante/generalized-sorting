import GeneralizedSorting.PublicSamplerSemantics
import GeneralizedSorting.RepeatedSamples
import GeneralizedSorting.BitProgramRun

namespace GeneralizedSorting.RandomRAM

/-- Probability/tape specification of one complete machine call. The padding
accounts for its exact environmental coin consumption; this is not an opcode. -/
def paddedSamplerProgram {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) : BitProgram (Extension Q) :=
  (drawBits (publicSamplerBits N p)).map (fun digits =>
    ((publicSamplerSpec Q p).run (tapeOfDigits (reverseDigits (publicSamplerBits N p) digits)) 0).1)

theorem paddedSamplerProgram_run {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) (tape : ℕ → Fin 2) (offset : ℕ) :
    (paddedSamplerProgram Q p).run tape offset =
      (((publicSamplerSpec Q p).run (reversedPrefix tape offset (publicSamplerBits N p)) 0).1,
        offset + publicSamplerBits N p) := by
  simp only [paddedSamplerProgram, BitProgram.run_map, drawBits_run, reversedPrefix]

theorem paddedSamplerProgram_law {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) : (paddedSamplerProgram Q p).law = (publicSamplerSpec Q p).law := by
  rw [paddedSamplerProgram, BitProgram.law_map, drawBits_law]
  exact (publicSamplerSpec Q p).reverse_fair_tape_law _ (publicSamplerSpec_bits Q p)

theorem paddedSamplerProgram_bits {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) : (paddedSamplerProgram Q p).bitCount ≤ publicSamplerBits N p := by
  exact ((drawBits _).map_bits_le _).trans (drawBits_count _)

def drawListProgram {α : Type*} (p : BitProgram α) : ℕ → BitProgram (List α)
  | 0 => .ret []
  | count + 1 => p.bind (fun x => (drawListProgram p count).map (x :: ·))

theorem drawListProgram_law {α : Type*} (p : BitProgram α) (count : ℕ) :
    (drawListProgram p count).law = (sampleVector p.law count).map List.ofFn := by
  induction count with
  | zero => simp [drawListProgram, BitProgram.law, sampleVector, PMF.pure_map]
  | succ count ih =>
    simp only [drawListProgram, BitProgram.law_bind, BitProgram.law_map, ih,
      sampleVector, PMF.map_bind, PMF.map_comp]
    congr 1
    funext x
    congr 1
    funext ys
    simp [List.ofFn_succ]

theorem drawListProgram_bits {α : Type*} (p : BitProgram α) (count : ℕ) :
    (drawListProgram p count).bitCount ≤ count * p.bitCount := by
  induction count with
  | zero => simp [drawListProgram, BitProgram.bitCount]
  | succ count ih =>
    have hh := p.bind_bits_le (fun x => (drawListProgram p count).map (x :: ·))
      (count * p.bitCount) (fun x => ((drawListProgram p count).map_bits_le _).trans ih)
    simpa [drawListProgram, Nat.succ_mul, Nat.add_comm] using hh

def publicSampleList {N : ℕ} (Q : Finset (Fin N × Fin N)) [Nonempty (Extension Q)]
    (p : ℕ) (tape : ℕ → Fin 2) : ℕ → ℕ → List (Extension Q)
  | 0, _ => []
  | count + 1, offset =>
      ((publicSamplerSpec Q p).run (reversedPrefix tape offset (publicSamplerBits N p)) 0).1 ::
        publicSampleList Q p tape count (offset + publicSamplerBits N p)

theorem publicSampleList_length {N : ℕ} (Q : Finset (Fin N × Fin N)) [Nonempty (Extension Q)]
    (p count : ℕ) (tape : ℕ → Fin 2) (offset : ℕ) : (publicSampleList Q p tape count offset).length = count := by
  induction count generalizing offset with
  | zero => rfl
  | succ count ih => simp [publicSampleList, ih]

theorem drawListProgram_padded_run {N : ℕ} (Q : Finset (Fin N × Fin N)) [Nonempty (Extension Q)]
    (p count : ℕ) (tape : ℕ → Fin 2) (offset : ℕ) :
    (drawListProgram (paddedSamplerProgram Q p) count).run tape offset =
      (publicSampleList Q p tape count offset, offset + count * publicSamplerBits N p) := by
  induction count generalizing offset with
  | zero => simp [drawListProgram, BitProgram.run, publicSampleList]
  | succ count ih =>
    simp [drawListProgram, BitProgram.run_bind, BitProgram.run_map, paddedSamplerProgram_run,
      ih, publicSampleList, Nat.succ_mul, Nat.add_assoc, Nat.add_comm]

end GeneralizedSorting.RandomRAM
