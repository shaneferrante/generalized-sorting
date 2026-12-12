import GeneralizedSorting.RandomTapeBlock
import GeneralizedSorting.MachineSampleWalk

namespace GeneralizedSorting.RandomRAM

def randomSampleBlock : Block 26 := .seq generateTapeBlock (.pure Machine.sampleWalkCode)

def randomSampleBudget (N trials steps B : ℕ) : ℕ := 6 * B + 4 + Machine.sampleWalkBudget N trials steps

theorem generatedTape_data (tape : ℕ → Fin 2) (offset B : ℕ) :
    Machine.Data.list (((bitSegment tape offset B).map (fun b => Machine.Data.unary b.val)).reverse) =
      Machine.tapeData (reversedPrefix tape offset B) 0 B [] := by
  simp only [Machine.tapeData, Nat.sub_zero, List.append_nil, reversedPrefix_segment, List.map_reverse]

theorem randomSampleBlock_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (x : Extension Q)
    (hn : 2 ≤ N) (trials steps B : ℕ) (hB : steps * (trials * rejectionBits (extensionLabelCount N)) ≤ B)
    (s : Machine.Store 26) (h0 : s 0 = Machine.Data.unary B)
    (h19 : s 19 = Machine.columnsData (Machine.directedColumns Q))
    (h20 : s 20 = Machine.Data.list (Machine.rankValues x.val))
    (h22 : s 22 = Machine.Data.unary N) (h23 : s 23 = Machine.Data.unary trials)
    (h25 : s 25 = Machine.Data.unary steps) (tape : ℕ → Fin 2) (offset : ℕ) :
    ∃ out c, BlockExec tape randomSampleBlock s offset out (offset + B) c ∧ c ≤ randomSampleBudget N trials steps B ∧
      out 9 = Machine.Data.list (Machine.rankValues
        ((extensionWalkProgram Q hn trials steps x).run (reversedPrefix tape offset B) 0).1.val) ∧
      out 24 = Machine.tapeData (reversedPrefix tape offset B)
        ((extensionWalkProgram Q hn trials steps x).run (reversedPrefix tape offset B) 0).2 B [] := by
  obtain ⟨mid, hg, hg24⟩ := generateTapeBlock_exec B s h0 tape offset
  have hg19 := (hg.frame 19 (by decide)).trans h19
  have hg20 := (hg.frame 20 (by decide)).trans h20
  have hg22 := (hg.frame 22 (by decide)).trans h22
  have hg23 := (hg.frame 23 (by decide)).trans h23
  have hg25 := (hg.frame 25 (by decide)).trans h25
  obtain ⟨out, c, he, hc, ho9, ho24⟩ := Machine.sampleWalkCode_exec Q x hn trials steps
    (reversedPrefix tape offset B) 0 B [] (by simpa using hB) mid hg19 hg20 hg22 hg23
    (hg24.trans (generatedTape_data tape offset B)) hg25
  refine ⟨out, 1 + (6 * B + 3) + c, BlockExec.seq hg (BlockExec.pure he (offset + B)), ?_, ho9, ho24⟩
  dsimp [randomSampleBudget]
  omega

theorem randomSampleBudget_polynomial (N trials steps B : ℕ) : randomSampleBudget N trials steps B ≤
    6 * B + steps * (trials * (120 * N ^ 6 + 112 * N ^ 3 + 59) +
      54 * N ^ 3 + 46 * N ^ 2 + 96 * N + 181) + 7 := by
  have hh := Machine.sampleWalkBudget_polynomial N trials steps
  dsimp [randomSampleBudget]
  omega

end GeneralizedSorting.RandomRAM
