import GeneralizedSorting.BitProgram

/-! Actual independent repeated draws, with a matching bounded-bit program.
No independence assumption is needed: it follows from fresh sequential binds.
-/

namespace GeneralizedSorting

noncomputable def sampleVector {α : Type*} (p : PMF α) : (count : ℕ) → PMF (Fin count → α)
  | 0 => PMF.pure (fun i => i.elim0)
  | count + 1 => p.bind (fun a => (sampleVector p count).map (fun rest => Fin.cons a rest))

theorem sampleVector_expect_succ {α : Type*} [Fintype α] (p : PMF α) (count : ℕ)
    (f : (Fin (count + 1) → α) → ℝ) :
    finiteExpect (sampleVector p (count + 1)) f =
      finiteExpect p (fun a => finiteExpect (sampleVector p count) (fun rest => f (Fin.cons a rest))) := by
  rw [sampleVector, finiteExpect_bind]
  simp_rw [finiteExpect_map]

def sampleVectorProgram {α : Type*} (p : BitProgram α) : (count : ℕ) → BitProgram (Fin count → α)
  | 0 => .ret (fun i => i.elim0)
  | count + 1 => p.bind (fun a => (sampleVectorProgram p count).map (fun rest => Fin.cons a rest))

theorem sampleVectorProgram_law {α : Type*} (p : BitProgram α) (count : ℕ) :
    (sampleVectorProgram p count).law = sampleVector p.law count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [sampleVectorProgram, BitProgram.law_bind]
    simp_rw [BitProgram.law_map, ih]
    rfl

theorem sampleVectorProgram_bits {α : Type*} (p : BitProgram α) (count : ℕ) :
    (sampleVectorProgram p count).bitCount ≤ count * p.bitCount := by
  induction count with
  | zero => simp [sampleVectorProgram, BitProgram.bitCount]
  | succ count ih =>
    rw [sampleVectorProgram]
    have h := p.bind_bits_le
      (fun a => (sampleVectorProgram p count).map
        (fun rest => (Fin.cons a rest : Fin (count + 1) → α)))
      (count * p.bitCount) (fun a => ((sampleVectorProgram p count).map_bits_le _).trans ih)
    nlinarith

end GeneralizedSorting
