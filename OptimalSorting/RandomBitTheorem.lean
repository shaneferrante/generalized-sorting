import OptimalSorting.BitBudget
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace OptimalSorting.DrawWork
open Model FairCompiler SampleCount Phases Polynomial

/-- The explicit uniform bit budget is a single polynomial in the vertex
count, including the cost of rejection, failed calls and the repair loop. -/
theorem bitLimit_polynomial : ∃ P : Polynomial ℕ, ∀ n, P.eval n = bitLimit n := by
  let x : Polynomial ℕ := X
  let seed := (32*512^2*28)*(2*(x+1))^14*(x+2)
  let H := 1+x+x^2+2*x+2*x^2+2240*x*(x+2)+C PairParameters.flagDraws+seed
  let pass := H*(H*H)+H*H
  let pair := H*(H+H*H)+(pass+pass)
  let pred := (128*(C Partial.coarseDenominator)^2*x)*x^2+3*pair
  let block := (x+2)*(pred+pair)
  let stages := 2*(x+2)*block+(x+4)^3*pred
  let draws := stages+2*((x+1)^3*(9*(x+1)*x^2))
  refine ⟨draws*((x+32)+draws),?_⟩
  intro n
  simp only [draws,stages,block,pred,pair,pass,H,seed,x,eval_mul,eval_add,eval_pow,
    eval_one,eval_X,eval_C,bitLimit,drawLimit,repairLimit,stagesLimit,blockLimit,predictorLimit,
    pairLimit,passLimit,sampleLimit,seedLimit]
  norm_num

/-- One public polynomial tape length suffices simultaneously for every graph,
hidden order, and possible sequence of coin flips at a given n. -/
theorem fair_sorting_with_polynomial_randomness :
    ∃ P : Polynomial ℕ, ∀ n (G : Graph n) (h : Hidden G),
      (∀ bits i, (run h bits (sort G) i).value = h.order ∧ (run h bits (sort G) i).bits ≤ P.eval n) ∧
      (2 ≤ n → average (fun w : Tape (P.eval n) Bool => ((run h (tape w) (sort G) 0).queries:ℝ)) ≤
        ((idealQueryFactor+1:ℕ)*(3/Real.log 2))*(n:ℝ)*Real.log n) := by
  obtain ⟨P,hP⟩ := bitLimit_polynomial
  refine ⟨P,?_⟩
  intro n G h
  rw [hP]
  exact ⟨fun bits i => ⟨sort_exact G h bits i,(run_bits h _ bits i).trans (sort_bits G)⟩,
    fun hn => (fair_sorting_queries G h hn).2 _ (sort_bits G)⟩

end OptimalSorting.DrawWork
