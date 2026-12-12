import GeneralizedSorting.MachineArithmetic
import GeneralizedSorting.GraphEncoding

namespace GeneralizedSorting.Machine

/-- Inputs: unary row in 0, dimension in 1, column in 2, graph table in 6.
The program computes the row-major address and returns the graph bit in 7. -/
def graphArithmeticRegisters : Fin 6 → Fin 8 := ![0, 1, 2, 3, 4, 5]
def graphLookupRegisters : Fin 3 → Fin 8 := ![2, 6, 7]
def graphAccessCode : Code 8 := .seq
  (multiplyAddCode.rename graphArithmeticRegisters) (lookupCode.rename graphLookupRegisters)

theorem graphArithmeticRegisters_injective : Function.Injective graphArithmeticRegisters := by decide
theorem graphLookupRegisters_injective : Function.Injective graphLookupRegisters := by decide

def graphAccessCost (N u v : ℕ) : ℕ := 8 * u * N + 8 * N + 4 * v + 7

theorem graphAccessCode_exec {N : ℕ} (enc : GraphEncoding N) (u v : Fin N) (s : Store 8)
    (h0 : s 0 = Data.unary u.val) (h1 : s 1 = Data.unary N) (h2 : s 2 = Data.unary v.val)
    (h6 : s 6 = graphData enc) :
    ∃ out, Exec graphAccessCode s out (graphAccessCost N u.val v.val) ∧
      out 7 = Data.bit (graphBitAt enc.bits u v) := by
  obtain ⟨small, hs, hs2, _, _⟩ := multiplyAddCode_exec u.val N v.val
    (s ∘ graphArithmeticRegisters) h0 h1 h2
  obtain ⟨mid, hm, hp⟩ := hs.rename graphArithmeticRegisters graphArithmeticRegisters_injective s rfl
  have hm2 : mid 2 = Data.unary (graphIndex u v).val := by
    simpa only [graphIndex_value] using (congrFun hp 2).trans hs2
  have hm6 : mid 6 = graphData enc := (hm.frame 6 (by decide)).trans h6
  obtain ⟨smallOut, ho, ho2, _, _⟩ := lookupCode_exec (graphIndex u v).val
    (enc.bits.map Data.bit) (mid ∘ graphLookupRegisters) hm2 hm6
  obtain ⟨out, hout, hpout⟩ := ho.rename graphLookupRegisters graphLookupRegisters_injective mid rfl
  refine ⟨out, ?_, (congrFun hpout 2).trans (ho2.trans ?_)⟩
  · have hh := Exec.seq hm hout
    convert hh using 1
    simp only [graphAccessCost, graphIndex_value]
    ring
  · simp only [List.getElem?_map, graphBitAt]
    cases enc.bits[(graphIndex u v).val]? <;> rfl

theorem graphAccessCost_bound {N : ℕ} (u v : Fin N) :
    graphAccessCost N u.val v.val ≤ 8 * N ^ 2 + 12 * N + 7 := by
  have hu : u.val ≤ N := u.isLt.le
  have hv : v.val ≤ N := v.isLt.le
  have hmul := Nat.mul_le_mul_right N hu
  dsimp [graphAccessCost]
  nlinarith

theorem graphAccessCode_run {N : ℕ} (enc : GraphEncoding N) (u v : Fin N) (s : Store 8)
    (h0 : s 0 = Data.unary u.val) (h1 : s 1 = Data.unary N) (h2 : s 2 = Data.unary v.val)
    (h6 : s 6 = graphData enc) :
    let out := run (graphAccessCost N u.val v.val) ⟨[graphAccessCode], s⟩
    out.pending = [] ∧ out.store 7 = Data.bit (decide (enc.graph.Adj u v)) := by
  obtain ⟨out, he, ho⟩ := graphAccessCode_exec enc u v s h0 h1 h2 h6
  rw [he.run]
  exact ⟨rfl, by simpa [GraphEncoding.graph] using ho⟩

end GeneralizedSorting.Machine
