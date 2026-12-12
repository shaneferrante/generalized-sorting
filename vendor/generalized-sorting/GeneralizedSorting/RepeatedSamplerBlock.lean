import GeneralizedSorting.RandomBlockRename
import GeneralizedSorting.PaddedPublicSampler

namespace GeneralizedSorting.RandomRAM

def sampler30Registers : Fin 26 → Fin 30 := Fin.castLE (by decide)
theorem sampler30Registers_injective : Function.Injective sampler30Registers := by decide

/-- Encoding used in the specification; the machine builds each table itself. -/
def sampleRankData {N : ℕ} {Q : Finset (Fin N × Fin N)} (x : Extension Q) : Machine.Data :=
  .list (Machine.rankValues x.val)

/-- Q19 and N22 are persistent public input. Counter26, accumulator27,
count28 and precision29 are outside the sampler's register range. -/
def repeatSampleBody : Block 30 := .seq (.pure (.op (.copy 21 29)))
  (.seq (publicSamplerBlock.rename sampler30Registers)
    (.pure (.seq (.op (.pair 27 9 27)) (.op (.right 26 26)))))

def repeatSampleLoop : Block 30 := .loop 26 repeatSampleBody

set_option maxRecDepth 5000 in
theorem repeatSampleBody_exec {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p k : ℕ) (acc : List Machine.Data) (s : Machine.Store 30)
    (h19 : s 19 = Machine.columnsData (Machine.directedColumns Q))
    (h22 : s 22 = Machine.Data.unary N) (h29 : s 29 = Machine.Data.unary p)
    (h26 : s 26 = Machine.Data.unary (k + 1)) (h27 : s 27 = Machine.Data.list acc)
    (tape : ℕ → Fin 2) (offset : ℕ) :
    ∃ out c, BlockExec tape repeatSampleBody s offset out (offset + publicSamplerBits N p) c ∧
      c ≤ publicSamplerBudget N p + 6 ∧ out 26 = Machine.Data.unary k ∧
      out 27 = Machine.Data.list (sampleRankData
        ((publicSamplerSpec Q p).run (reversedPrefix tape offset (publicSamplerBits N p)) 0).1 :: acc) := by
  let a := (Machine.Op.copy (21 : Fin 30) 29).apply s
  obtain ⟨small, c, he, hc, ho9⟩ := publicSamplerBlock_total Q p (a ∘ sampler30Registers)
    (by simp [a, Machine.Op.apply, sampler30Registers, h19])
    (by simp [a, Machine.Op.apply, sampler30Registers, h29])
    (by simp [a, Machine.Op.apply, sampler30Registers, h22]) tape offset
  obtain ⟨b, hb, hp⟩ := he.rename sampler30Registers sampler30Registers_injective a rfl
  have hb26 : b 26 = Machine.Data.unary (k + 1) := by
    simpa [a, Machine.Op.apply] using (hb.frame 26 (by decide)).trans h26
  have hb27 : b 27 = Machine.Data.list acc := by
    simpa [a, Machine.Op.apply] using (hb.frame 27 (by decide)).trans h27
  let d := (Machine.Op.pair (27 : Fin 30) 9 27).apply b
  let out := (Machine.Op.right (26 : Fin 30) 26).apply d
  refine ⟨out, c + 6, ?_, by omega, ?_, ?_⟩
  · have hh := BlockExec.seq (BlockExec.pure (tape := tape) (Machine.Exec.op (.copy 21 29) s) offset)
      (BlockExec.seq hb (BlockExec.pure (Machine.Exec.seq (Machine.Exec.op (.pair 27 9 27) b)
        (Machine.Exec.op (.right 26 26) d)) (offset + publicSamplerBits N p)))
    convert hh using 1
    omega
  · simp [out, d, Machine.Op.apply, hb26, Machine.Data.unary, Machine.Data.right]
  · have hb9 := (congrFun hp 9).trans ho9
    simpa [out, d, Machine.Op.apply, hb27, sampleRankData, Machine.Data.list] using
      congrArg (fun z => Machine.Data.pair z (Machine.Data.list acc)) hb9

set_option maxRecDepth 5000 in
theorem repeatSampleLoop_exec {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p count : ℕ) (acc : List Machine.Data) (s : Machine.Store 30)
    (h19 : s 19 = Machine.columnsData (Machine.directedColumns Q))
    (h22 : s 22 = Machine.Data.unary N) (h29 : s 29 = Machine.Data.unary p)
    (h26 : s 26 = Machine.Data.unary count) (h27 : s 27 = Machine.Data.list acc)
    (tape : ℕ → Fin 2) (offset : ℕ) :
    ∃ out c, BlockExec tape repeatSampleLoop s offset out (offset + count * publicSamplerBits N p) c ∧
      c ≤ count * (publicSamplerBudget N p + 7) + 1 ∧ out 26 = .nil ∧
      out 27 = Machine.Data.list (((publicSampleList Q p tape count offset).map sampleRankData).reverse ++ acc) := by
  induction count generalizing s acc offset with
  | zero =>
    refine ⟨s, 1, ?_, by simp, h26, ?_⟩
    · simpa using BlockExec.loop_nil (tape := tape) (body := repeatSampleBody) (offset := offset) h26
    · simpa [publicSampleList] using h27
  | succ count ih =>
    obtain ⟨a, ca, ha, hca, ha26, ha27⟩ := repeatSampleBody_exec Q p count acc s h19 h22 h29 h26 h27 tape offset
    obtain ⟨out, c, he, hc, ho26, ho27⟩ := ih _ a
      ((ha.frame 19 (by decide)).trans h19) ((ha.frame 22 (by decide)).trans h22)
      ((ha.frame 29 (by decide)).trans h29) ha26 ha27 (offset + publicSamplerBits N p)
    refine ⟨out, 1 + ca + c, ?_, ?_, ho26, ?_⟩
    · have hh := BlockExec.loop_pair (by simpa only [Machine.Data.unary] using h26) ha he
      convert hh using 1
      simp only [Nat.succ_mul]
      omega
    · simp only [Nat.succ_mul]
      omega
    · simpa [publicSampleList, List.reverse_cons, List.append_assoc] using ho27

end GeneralizedSorting.RandomRAM
