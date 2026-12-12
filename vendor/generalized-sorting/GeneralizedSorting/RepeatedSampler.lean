import GeneralizedSorting.RepeatedSamplerBlock
import GeneralizedSorting.MachineSampleListReverse

namespace GeneralizedSorting.RandomRAM

/-- Public inputs Q19, N22, count28, precision29; chronological sample tables
are returned in27. Each call constructs and samples its own public extension. -/
def repeatedSamplerBlock : Block 30 :=
  .seq (.pure (.seq (.op (.copy 26 28)) (.op (.clear 27))))
    (.seq repeatSampleLoop (.pure Machine.sampleReverseCode))

def repeatedSamplerBudget (N p count : ℕ) : ℕ := count * (publicSamplerBudget N p + 13) + 11
def repeatedSamplerPolynomial (N p count : ℕ) : ℕ := count * (publicSamplerPolynomial N p + 13) + 11

theorem repeatedSamplerBudget_polynomial (N p count : ℕ) :
    repeatedSamplerBudget N p count ≤ repeatedSamplerPolynomial N p count := by
  exact Nat.add_le_add_right (Nat.mul_le_mul_left count (Nat.add_le_add_right
    (publicSamplerBudget_polynomial N p) 13)) 11

set_option maxRecDepth 5000 in
theorem repeatedSamplerBlock_exec {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p count : ℕ) (s : Machine.Store 30)
    (h19 : s 19 = Machine.columnsData (Machine.directedColumns Q))
    (h22 : s 22 = Machine.Data.unary N) (h28 : s 28 = Machine.Data.unary count)
    (h29 : s 29 = Machine.Data.unary p) (tape : ℕ → Fin 2) (offset : ℕ) :
    ∃ out c, BlockExec tape repeatedSamplerBlock s offset out (offset + count * publicSamplerBits N p) c ∧
      c ≤ repeatedSamplerBudget N p count ∧
      out 27 = Machine.Data.list ((publicSampleList Q p tape count offset).map sampleRankData) := by
  let a := (Machine.Op.copy (26 : Fin 30) 28).apply s
  let b := (Machine.Op.clear (27 : Fin 30)).apply a
  obtain ⟨d, c, hd, hc, _, hd27⟩ := repeatSampleLoop_exec Q p count [] b
    (by simp [b, a, Machine.Op.apply, h19]) (by simp [b, a, Machine.Op.apply, h22])
    (by simp [b, a, Machine.Op.apply, h29]) (by simp [b, a, Machine.Op.apply, h28])
    (by simp [b, Machine.Op.apply, Machine.Data.list]) tape offset
  obtain ⟨out, he, ho, _⟩ := Machine.sampleReverseCode_exec
    ((publicSampleList Q p tape count offset).map sampleRankData).reverse d (by simpa using hd27)
  have hlen : ((publicSampleList Q p tape count offset).map sampleRankData).reverse.length = count := by
    simp [publicSampleList_length]
  refine ⟨out, c + 6 * count + 10, ?_, ?_, by simpa using ho⟩
  · have hh := BlockExec.seq (BlockExec.pure (tape := tape)
      (Machine.Exec.seq (Machine.Exec.op (.copy 26 28) s) (Machine.Exec.op (.clear 27) a)) offset)
      (BlockExec.seq hd (BlockExec.pure he (offset + count * publicSamplerBits N p)))
    convert hh using 1
    simp only [hlen]
    omega
  · dsimp only [repeatedSamplerBudget]
    nlinarith

end GeneralizedSorting.RandomRAM
