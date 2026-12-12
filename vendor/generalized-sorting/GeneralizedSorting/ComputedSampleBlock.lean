import GeneralizedSorting.RandomSampleBlock
import GeneralizedSorting.MachineSampleBitBudget

namespace GeneralizedSorting.RandomRAM

/-- Compute the required finite tape length, generate it in the same heap,
then execute the existing sampler walk. No random tape is an input. -/
def computedSampleBlock : Block 26 := .seq (.pure Machine.sampleBitBudgetCode) randomSampleBlock

def computedSampleBudget (N trials steps : ℕ) : ℕ := Machine.sampleBitBudgetCost N trials steps + 1 +
  randomSampleBudget N trials steps (Machine.sampleBitBudget N trials steps)

theorem computedSampleBlock_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (x : Extension Q)
    (hn : 2 ≤ N) (trials steps : ℕ) (s : Machine.Store 26)
    (h19 : s 19 = Machine.columnsData (Machine.directedColumns Q))
    (h20 : s 20 = Machine.Data.list (Machine.rankValues x.val))
    (h22 : s 22 = Machine.Data.unary N) (h23 : s 23 = Machine.Data.unary trials)
    (h25 : s 25 = Machine.Data.unary steps) (tape : ℕ → Fin 2) (offset : ℕ) :
    let B := Machine.sampleBitBudget N trials steps
    ∃ out c, BlockExec tape computedSampleBlock s offset out (offset + B) c ∧ c ≤ computedSampleBudget N trials steps ∧
      out 9 = Machine.Data.list (Machine.rankValues
        ((extensionWalkProgram Q hn trials steps x).run (reversedPrefix tape offset B) 0).1.val) ∧
      out 24 = Machine.tapeData (reversedPrefix tape offset B)
        ((extensionWalkProgram Q hn trials steps x).run (reversedPrefix tape offset B) 0).2 B [] := by
  obtain ⟨mid, hm, hm0⟩ := Machine.sampleBitBudgetCode_exec N trials steps s h22 h23 h25
  obtain ⟨out, c, he, hc, ho9, ho24⟩ := randomSampleBlock_exec Q x hn trials steps
    (Machine.sampleBitBudget N trials steps) (Machine.sampleBitBudget_sufficient N trials steps) mid hm0
    ((hm.frame 19 (by decide)).trans h19) ((hm.frame 20 (by decide)).trans h20)
    ((hm.frame 22 (by decide)).trans h22) ((hm.frame 23 (by decide)).trans h23)
    ((hm.frame 25 (by decide)).trans h25) tape offset
  refine ⟨out, 1 + Machine.sampleBitBudgetCost N trials steps + c,
    BlockExec.seq (BlockExec.pure hm offset) he, ?_, ho9, ho24⟩
  dsimp [computedSampleBudget]
  omega

def computedSamplePolynomial (N trials steps : ℕ) : ℕ :=
  steps * (trials * (120 * N ^ 6 + 132 * N ^ 3 + 59) +
    54 * N ^ 3 + 46 * N ^ 2 + 96 * N + 189) +
    4 * N ^ 3 * trials + 4 * N ^ 3 + 4 * N ^ 2 + 16 * N + 8 * trials + 57

theorem computedSampleBudget_polynomial (N trials steps : ℕ) :
    computedSampleBudget N trials steps ≤ computedSamplePolynomial N trials steps := by
  have hh := randomSampleBudget_polynomial N trials steps (Machine.sampleBitBudget N trials steps)
  calc
    _ ≤ Machine.sampleBitBudgetCost N trials steps + 1 +
      (6 * Machine.sampleBitBudget N trials steps + steps * (trials * (120 * N ^ 6 + 112 * N ^ 3 + 59) +
        54 * N ^ 3 + 46 * N ^ 2 + 96 * N + 181) + 7) := Nat.add_le_add_left hh _
    _ = _ := by unfold Machine.sampleBitBudgetCost Machine.sampleBitBudget computedSamplePolynomial; ring

end GeneralizedSorting.RandomRAM
