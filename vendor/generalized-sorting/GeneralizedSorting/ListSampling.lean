import GeneralizedSorting.BitProgram

/-! A public list sampler with explicit bounded-rejection failure. Successful
outputs are selected by an actual finite index, not by a choice oracle.
-/

namespace GeneralizedSorting

def sampleListProgram {α : Type*} (xs : List α) (trials : ℕ) : BitProgram (Option α) :=
  (boundedUniformProgram xs.length trials).map (fun i => i.map (fun j => xs.get j))

theorem sampleListProgram_law {α : Type*} (xs : List α) (trials : ℕ) :
    (sampleListProgram xs trials).law =
      (boundedUniform xs.length trials).map (fun i => i.map (fun j => xs.get j)) := by
  rw [sampleListProgram, BitProgram.law_map, boundedUniformProgram_law]

theorem sampleListProgram_support {α : Type*} (xs : List α) (trials : ℕ) (x : α)
    (hx : some x ∈ (sampleListProgram xs trials).law.support) : x ∈ xs := by
  rw [sampleListProgram_law] at hx
  obtain ⟨i, _, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  cases i with
  | none => simp at he
  | some i =>
    have he' : xs.get i = x := Option.some.inj he
    exact he' ▸ xs.get_mem i

theorem sampleListProgram_bits {α : Type*} (xs : List α) (trials : ℕ) :
    (sampleListProgram xs trials).bitCount ≤ trials * rejectionBits xs.length :=
  ((boundedUniformProgram xs.length trials).map_bits_le _).trans (boundedUniformProgram_bits _ _)

theorem sampleListProgram_failure {α : Type*} (xs : List α) (trials : ℕ) (hx : xs ≠ []) :
    ((sampleListProgram xs trials).law none).toReal ≤ (1 / 2 : ℝ) ^ trials := by
  classical
  rw [sampleListProgram_law, PMF.map_apply]
  simp only [tsum_fintype, Fintype.sum_option, Option.map_none, Option.map_some, if_true, reduceCtorEq, if_false,
    Finset.sum_const_zero, add_zero]
  exact boundedUniform_failure xs.length trials (List.length_pos_iff.mpr hx)

end GeneralizedSorting
