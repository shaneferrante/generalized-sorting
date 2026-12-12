import GeneralizedSorting.RepeatedSamplerLaw
import GeneralizedSorting.SampleVoteRefinement
import GeneralizedSorting.PredictionProgram

namespace GeneralizedSorting.RandomRAM

def predictionData {N : ℕ} (prediction : PairPrediction N) : Machine.Data :=
  .list ((List.ofFn (fun u => List.ofFn (fun v => Machine.Data.bit (prediction u v)))).flatten)

def listPredictionData {N : ℕ} {Q : Finset (Fin N × Fin N)} (xs : List (Extension Q)) : Machine.Data :=
  predictionData (Machine.listPredictsBefore xs)

theorem predictionData_nodes {N : ℕ} (prediction : PairPrediction N) :
    (predictionData prediction).nodes ≤ 2 * (N * N) := by
  let bits := (List.ofFn (fun u => List.ofFn (fun v => prediction u v))).flatten
  have he : predictionData prediction = Machine.Data.list (bits.map Machine.Data.bit) := by
    simp [predictionData, bits, List.map_flatten, List.map_ofFn, Function.comp_def]
  have hlen : bits.length = N * N := by
    simp [bits, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  rw [he]
  simpa only [hlen] using Machine.bit_list_nodes bits

theorem listPredictionData_ofFn {N count : ℕ} {Q : Finset (Fin N × Fin N)}
    (samples : Fin count → Extension Q) : listPredictionData (List.ofFn samples) = predictionData (predictsBefore samples) := by
  unfold listPredictionData
  congr 1
  funext u v
  exact Machine.listPredictsBefore_ofFn samples u v

/-- Tape specification of the forthcoming machine composition. Actual list
generation and table traversal have separate source proofs; this map is not
an added runtime instruction. -/
def paddedPredictionProgram {N : ℕ} (Q : Finset (Fin N × Fin N)) [Nonempty (Extension Q)]
    (confidence : ℕ) : BitProgram Machine.Data :=
  (drawListProgram (paddedSamplerProgram Q 16) (predictionSampleCount N confidence)).map listPredictionData

theorem paddedPredictionProgram_law {N : ℕ} (Q : Finset (Fin N × Fin N)) [Nonempty (Extension Q)]
    (hn : 2 ≤ N) (confidence : ℕ) :
    (paddedPredictionProgram Q confidence).law = (balancedPredictionProgram Q hn confidence).law.map predictionData := by
  simp only [paddedPredictionProgram, BitProgram.law_map, drawListProgram_law, paddedSamplerProgram_law,
    PMF.map_comp, balancedPredictionProgram, sampleVectorProgram_law, publicSamplerSpec, dif_pos hn]
  congr 1
  funext samples
  exact listPredictionData_ofFn samples

theorem paddedPredictionProgram_run {N : ℕ} (Q : Finset (Fin N × Fin N)) [Nonempty (Extension Q)]
    (confidence : ℕ) (tape : ℕ → Fin 2) (offset : ℕ) :
    (paddedPredictionProgram Q confidence).run tape offset =
      (listPredictionData (publicSampleList Q 16 tape (predictionSampleCount N confidence) offset),
        offset + predictionSampleCount N confidence * publicSamplerBits N 16) := by
  simp only [paddedPredictionProgram, BitProgram.run_map, drawListProgram_padded_run]

theorem predictor_exact_coin_budget (N confidence : ℕ) (hn : 2 ≤ N) :
    predictionSampleCount N confidence * publicSamplerBits N 16 = 1048576 * confidence * N ^ 15 := by
  simp only [predictionSampleCount, publicSamplerBits, if_pos hn]
  ring

theorem paddedPredictionProgram_bits {N : ℕ} (Q : Finset (Fin N × Fin N)) [Nonempty (Extension Q)]
    (hn : 2 ≤ N) (confidence : ℕ) :
    (paddedPredictionProgram Q confidence).bitCount ≤ 1048576 * confidence * N ^ 15 := by
  have hh := (drawListProgram_bits (paddedSamplerProgram Q 16) (predictionSampleCount N confidence)).trans
    (Nat.mul_le_mul_left _ (paddedSamplerProgram_bits Q 16))
  exact ((drawListProgram (paddedSamplerProgram Q 16) _).map_bits_le listPredictionData).trans
    (hh.trans_eq (predictor_exact_coin_budget N confidence hn))

theorem listPredictionData_small {N : ℕ} {Q : Finset (Fin N × Fin N)} (hn : N ≤ 1)
    (xs : List (Extension Q)) : listPredictionData xs = predictionData (fun u v : Fin N => decide (u < v)) := by
  unfold listPredictionData
  congr 1
  funext u v
  have heq : u = v := by apply Fin.ext; have hu := u.isLt; have hv := v.isLt; omega
  subst v
  simp [Machine.listPredictsBefore]

theorem paddedPredictionProgram_law_total {N : ℕ} (Q : Finset (Fin N × Fin N)) [Nonempty (Extension Q)]
    (confidence : ℕ) :
    (paddedPredictionProgram Q confidence).law = (zeroQueryPredictionProgram Q confidence).law.map predictionData := by
  by_cases hn : 2 ≤ N
  · simpa only [zeroQueryPredictionProgram, dif_pos hn] using paddedPredictionProgram_law Q hn confidence
  · have hs : N ≤ 1 := by omega
    have hf : (listPredictionData : List (Extension Q) → Machine.Data) =
        (fun _ => predictionData (fun u v : Fin N => decide (u < v))) := by
      funext xs
      exact listPredictionData_small hs xs
    simp only [paddedPredictionProgram, BitProgram.law_map, hf,
      zeroQueryPredictionProgram, dif_neg hn, BitProgram.law, PMF.pure_map]
    exact PMF.map_const _ _

end GeneralizedSorting.RandomRAM
