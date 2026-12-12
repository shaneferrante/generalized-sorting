import GeneralizedSorting.PublicSamplerBlock

namespace GeneralizedSorting.RandomRAM

/-- Total public specification, including deterministic empty/singleton cases. -/
def publicSamplerSpec {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) : BitProgram (Extension Q) :=
  if hn : 2 ≤ N then extensionSamplerProgram Q hn p else .ret (initialExtension Q inferInstance)

theorem publicSamplerSpec_bits {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) : (publicSamplerSpec Q p).bitCount ≤ publicSamplerBits N p := by
  by_cases hn : 2 ≤ N
  · simpa [publicSamplerSpec, publicSamplerBits, hn] using extensionSamplerProgram_bits Q hn p
  · simp [publicSamplerSpec, publicSamplerBits, hn, BitProgram.bitCount]

theorem publicSamplerBlock_total {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) (s : Machine.Store 26)
    (h19 : s 19 = Machine.columnsData (Machine.directedColumns Q))
    (h21 : s 21 = Machine.Data.unary p) (h22 : s 22 = Machine.Data.unary N)
    (tape : ℕ → Fin 2) (offset : ℕ) :
    ∃ out c, BlockExec tape publicSamplerBlock s offset out (offset + publicSamplerBits N p) c ∧
      c ≤ publicSamplerBudget N p ∧
      out 9 = Machine.Data.list (Machine.rankValues
        ((publicSamplerSpec Q p).run (reversedPrefix tape offset (publicSamplerBits N p)) 0).1.val) := by
  by_cases hn : 2 ≤ N
  · simpa only [publicSamplerSpec, dif_pos hn] using publicSamplerBlock_exec Q hn p s h19 h21 h22 tape offset
  · have hs : N ≤ 1 := by omega
    simpa [publicSamplerSpec, hn, publicSamplerBits, BitProgram.run] using
      publicSamplerBlock_small Q hs p s h19 h21 h22 tape offset

def publicSamplerPolynomial (N p : ℕ) : ℕ :=
  240 * p ^ 3 * N ^ 16 + 264 * p ^ 3 * N ^ 13 + 118 * p ^ 3 * N ^ 10 +
    8 * p ^ 2 * N ^ 8 + 24 * p ^ 2 * N ^ 5 + 54 * p * N ^ 8 + 46 * p * N ^ 7 +
    96 * p * N ^ 6 + 193 * p * N ^ 5 + 4 * N ^ 5 + 4 * N ^ 4 + 16 * N ^ 3 +
    68 * N ^ 2 + 102 * N + 16 * p + 163

theorem publicSamplerBudget_polynomial (N p : ℕ) : publicSamplerBudget N p ≤ publicSamplerPolynomial N p := by
  have hh := computedSampleBudget_polynomial N (samplerRetries N p) (mixingSteps N p)
  calc
    _ ≤ Machine.samplerSetupBudget N p + 7 + computedSamplePolynomial N (samplerRetries N p) (mixingSteps N p) :=
      Nat.add_le_add_left hh _
    _ = _ := by
      unfold Machine.samplerSetupBudget Machine.publicInitialRankBudget Machine.initialOrderBudget
        Machine.samplerParametersCost computedSamplePolynomial samplerRetries mixingSteps publicSamplerPolynomial
      ring

theorem publicSamplerSpec_event_bound {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) (hp : 0 < p) (A : Finset (Extension Q)) :
    |eventProbability (publicSamplerSpec Q p).law A - eventProbability (PMF.uniformOfFintype (Extension Q)) A| ≤
      2 * (p : ℝ)⁻¹ := by
  by_cases hn : 2 ≤ N
  · simpa [publicSamplerSpec, hn] using extensionSamplerProgram_event_bound Q hn p hp A
  · have hs : N ≤ 1 := by omega
    letI : Subsingleton (Extension Q) := ⟨fun x y => by
      apply Subtype.ext
      apply Equiv.ext
      intro i
      apply Fin.ext
      have hx := (x.val i).isLt
      have hy := (y.val i).isLt
      omega⟩
    letI : Unique (Extension Q) := ⟨⟨initialExtension Q inferInstance⟩, fun _ => Subsingleton.elim _ _⟩
    have heq : PMF.uniformOfFintype (Extension Q) = PMF.pure (initialExtension Q inferInstance) := by
      ext x
      have hx : x = initialExtension Q inferInstance := Subsingleton.elim _ _
      simp [PMF.uniformOfFintype_apply, Fintype.card_unique, hx]
    rw [heq]
    simp [publicSamplerSpec, hn, BitProgram.law]

end GeneralizedSorting.RandomRAM
