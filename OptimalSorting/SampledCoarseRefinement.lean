import OptimalSorting.SampledCoarseRAM

namespace OptimalSorting.SampledCoarseMachine
open Model SampleCount Finset Incidences FiniteProgram FairCompiler
open GeneralizedSorting GeneralizedSorting.Machine
open CoarseCountMachine (count)
variable {n : ℕ} {G : Graph n} {α : Type}

theorem compiled_fixed (h : Hidden G) (bits fixed : ℕ → Bool) (p rescue : Program G α) (j cap i : ℕ) :
    let z := Model.run h fixed p j
    Model.run h bits (compile rescue (ofFixed fixed p j) cap) i = ⟨z.value,z.queries,0⟩ := by
  induction p generalizing j with
  | done => rfl
  | ask e k ih => simp only [ofFixed,compile,Model.run,ih]
  | coin k ih => simpa only [ofFixed,Model.run] using ih (fixed j) (j+1)

theorem coarse_run (F : Finset (Edge G)) (hF : F.Nonempty) (h : Hidden G) (bits : ℕ → Bool)
    (rescue : Program G (List (Vertex n))) (cap i : ℕ) :
    let v := VectorDraw.choices (edgeList F).length (SamplerWork.coinTape bits) (count n) cap i
    let z : Model.Run (List (Vertex n)) := match v.value with
      | none => Model.run h bits rescue v.next
      | some w => ⟨topSort (trueArcs h (training F w)) univ n,count n,0⟩
    Model.run h bits (compile rescue (Partial.coarseDraw F hF Partial.coarseDenominator) cap) i =
      ⟨z.value,z.queries,(v.next-i)+z.bits⟩ := by
  have hp : 0 < (edgeList F).length := by rw [edgeList_length]; exact hF.card_pos
  have hh := VectorDraw.compile_vector hp (Partial.edgeEnum F) h bits rescue (count n) cap i
    (fun w => ofFixed (fun _ => false) (Coarse.coarse G F w) 0)
  unfold Partial.coarseDraw onDraw Partial.edgeDraw
  dsimp only at hh ⊢
  rw [show Coarse.sampleSize Partial.coarseDenominator n = count n from rfl,hh]
  cases hv : (VectorDraw.choices (edgeList F).length (SamplerWork.coinTape bits) (count n) cap i).value with
  | none => rfl
  | some w =>
    simp only [compiled_fixed,Coarse.coarse,run_queryList,empty_union,Nat.add_zero]
    simp [training,Coarse.training]

/-- On success the compiled training routine and the high-level algorithm have
the same physical query count, random-bit cursor, and degree-split tables.
Rejection reports failure before any comparison and gives rescue the same cursor. -/
theorem coarse_refinement (F : Finset (Edge G)) (hF : F.Nonempty) (h : Hidden G) (bits : ℕ → Bool)
    (rescue : Program G (List (Vertex n))) (cap i q : ℕ) :
    let r := wordResult F h (SamplerWork.coinTape bits) cap i q
    let z := Model.run h bits (compile rescue (Partial.coarseDraw F hF Partial.coarseDenominator) cap) i
    let a := predictArray F (orderPredict z.value) (F.card ⌈/⌉ n)
    let ok := r.value.state.readData 1 (r.value.state.regs 29)
    (ok = Data.bit true ∧ r.nextBit = i+z.bits ∧ r.queries = q+z.queries ∧
      r.value.state.readData (SplitMachine.outputSize n F.card) (r.value.state.regs 18) = SplitMachine.table a false ∧
      r.value.state.readData (SplitMachine.outputSize n F.card) (r.value.state.regs 15) = SplitMachine.table a true) ∨
    (ok = Data.bit false ∧ r.queries = q ∧ z.value = (Model.run h bits rescue r.nextBit).value ∧
      z.queries = (Model.run h bits rescue r.nextBit).queries ∧ i+z.bits = r.nextBit+(Model.run h bits rescue r.nextBit).bits) := by
  let tape := SamplerWork.coinTape bits
  let v := VectorDraw.choices (edgeList F).length tape (count n) cap i
  obtain ⟨_,hb,hq,_,hok,ht⟩ := word_result F h tape cap i q
  have hz := coarse_run F hF h bits rescue cap i
  have hge : i ≤ v.next := VectorDraw.next_ge ..
  dsimp only at hz ⊢
  rw [hz,hb,hq,hok]
  simp only [← show tape = SamplerWork.coinTape bits from rfl,
    ← show v = VectorDraw.choices (edgeList F).length tape (count n) cap i from rfl]
  cases hv : v.value with
  | none =>
    right
    simp only [Option.isSome_none,Bool.false_eq_true,if_false,Nat.add_zero,true_and]
    omega
  | some w =>
    left
    obtain ⟨h18,h15⟩ := ht w hv
    simp only [Option.isSome_some,if_true,Nat.add_zero,true_and]
    exact ⟨by omega,h18,h15⟩

end OptimalSorting.SampledCoarseMachine
