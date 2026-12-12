import OptimalSorting.CallTrace
import OptimalSorting.SampledCoarseRefinement

namespace OptimalSorting.SampledCoarseMachine
open Model FiniteProgram FairCompiler Incidences SampleCount Finset GeneralizedSorting CallTrace
open CoarseCountMachine (count)
variable {n : ℕ} {G : Graph n}

def ordering {k : ℕ} (F : Finset (Edge G)) (h : Hidden G) (w : Tape k (Fin (edgeList F).length)) :=
  topSort (trueArcs h (training F w)) univ n

def trace (F : Finset (Edge G)) (h : Hidden G) (tape : ℕ → Fin 2) (cap i : ℕ) : CallTrace.Result (List (Vertex n)) :=
  let v := VectorDraw.choices (edgeList F).length tape (count n) cap i
  sampled v (fun w => ⟨ordering F h w,count n,0⟩)

theorem traces (F : Finset (Edge G)) (hF : F.Nonempty) (h : Hidden G) (bits : ℕ → Bool) (cap i : ℕ) :
    Traces (Partial.coarseDraw F hF Partial.coarseDenominator) h bits cap i (trace F h (SamplerWork.coinTape bits) cap i) := by
  intro β rescue k
  let d := (edgeList F).length
  let v := VectorDraw.choices d (SamplerWork.coinTape bits) (count n) cap i
  have hp : 0<d := by dsimp [d]; rw [edgeList_length]; exact hF.card_pos
  let post := fun w : Tape (count n) F => ofFixed (fun _ => false) (Coarse.coarse G F w) 0
  have hh := VectorDraw.compile_vector hp (Partial.edgeEnum F) h bits rescue (count n) cap i (fun w => (post w).bind k)
  unfold Partial.coarseDraw onDraw Partial.edgeDraw
  rw [ColumnDraw.bind_assoc,show Coarse.sampleSize Partial.coarseDenominator n = count n from rfl,hh]
  simp only [trace,sampled,CallTrace.Result.resume,← show v = VectorDraw.choices (edgeList F).length (SamplerWork.coinTape bits) (count n) cap i from rfl]
  cases hv : v.value with
  | none => simp [v]
  | some w =>
    simp only [Option.map_some,Option.getD_some,Option.elim,post,fixed_bind,Coarse.coarse,run_queryList,empty_union,
      Coarse.training,List.length_ofFn]
    rfl

end OptimalSorting.SampledCoarseMachine
