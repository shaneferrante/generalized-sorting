import GeneralizedSorting.FourThirdsBalance
import GeneralizedSorting.PredictionConfidence

/-! Executable parameters and the full four-thirds prediction guarantee.
This is preprocessing for prediction repair, not the final sorting theorem.
-/

namespace GeneralizedSorting

open Finset

def predictAllProgram {N : ℕ} {G : Input N} (entry : PredictedEdges G) (C : ℕ)
    (Q : Finset (Fin N × Fin N)) : QueryProgram G (PredictedEdges G) :=
  fullPredictionProgram (stoppingThreshold N) (predictionConfidence N C) (reductionFuel N) entry Q

noncomputable def predictionErrorEvent {N : ℕ} {G : Input N} (h : HiddenOrder G) : Finset (PredictedEdges G) := by
  classical
  exact univ.filter (fun P => 10 * fourThirdsScale N < ((arcErrors h P.arcs).card : ℝ))

def predictionQueryConstant (C : ℕ) : ℕ := 2 * reduceQueryConstant (C + 6) + 600 * (C + 12)

theorem predictAllProgram_failure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (C : ℕ) (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G) (hQ : Compatible Q h.rank)
    (hn : 0 < N) :
    eventProbability ((predictAllProgram entry C Q).law (fun q => q.answer h))
      (predictionErrorEvent h) ≤ (((N + 1 : ℕ) : ℝ) ^ C)⁻¹ := by
  classical
  have hbase := fullPredictionProgram_failure entry (stoppingThreshold N) (predictionConfidence N C)
    (reductionFuel N) Q h hQ hn (predictionConfidence_pos N C) (stoppingThreshold_density hn)
    (reductionFuel_suffices entry.arcs _ (stoppingThreshold_pos hn))
  apply (eventProbability_mono_support _ (B := fullPredictionFailure h (stoppingThreshold N) (reductionFuel N)) ?_).trans
    (hbase.trans (prediction_failure_scale C hn))
  intro P _ hp
  simp only [predictionErrorEvent, fullPredictionFailure, mem_filter, mem_univ, true_and] at hp ⊢
  exact (retained_errors_balance hn).trans_lt hp

theorem predictAllProgram_queries {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (C : ℕ) (Q : Finset (Fin N × Fin N)) (hn : 0 < N) :
    ((predictAllProgram entry C Q).queryCount : ℝ) ≤ (predictionQueryConstant C : ℝ) * fourThirdsScale N := by
  have hbase := fullPredictionProgram_queries (stoppingThreshold N) (C + 6) (reductionFuel N)
    entry Q hn (stoppingThreshold_pos hn)
  change ((fullPredictionProgram _ ((N + 1) ^ (C + 6)) _ entry Q).queryCount : ℝ) ≤ _
  apply hbase.trans
  have hred := mul_le_mul_of_nonneg_left (reduction_balance hn)
    (show (0 : ℝ) ≤ 2 * (reduceQueryConstant (C + 6) : ℝ) by positivity)
  have hterm := mul_le_mul_of_nonneg_left
    (add_le_add (terminal_sqrt_balance hn) (terminal_scale_balance hn))
    (show (0 : ℝ) ≤ 60 * ((C : ℝ) + 12) by positivity)
  have hscale : 2 * (reductionQueryScale N (C + 6) : ℝ) / stoppingThreshold N =
      2 * (reduceQueryConstant (C + 6) : ℝ) *
        ((N : ℝ) ^ 3 * (Nat.clog 2 (N + 1) : ℝ) ^ 2 / stoppingThreshold N) := by
    simp only [reductionQueryScale, Nat.cast_mul, Nat.cast_pow]; ring
  rw [hscale]
  simp only [predictionQueryConstant, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

theorem predictAllProgram_covers {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (C : ℕ) (Q : Finset (Fin N × Fin N)) (h : HiddenOrder G) (out : PredictedEdges G)
    (ho : out ∈ ((predictAllProgram entry C Q).law (fun q => q.answer h)).support) (u v : Fin N) :
    underlyingEdges out.arcs u v ↔ underlyingEdges entry.arcs u v :=
  fullPredictionProgram_covers entry _ _ _ Q h out ho u v

def publicGraphPrediction {N : ℕ} (G : Input N) [DecidableRel G.Adj] (C : ℕ) : QueryProgram G (PredictedEdges G) :=
  predictAllProgram (publicEdges G) C ∅

theorem publicGraphPrediction_covers {N : ℕ} (G : Input N) [DecidableRel G.Adj]
    (C : ℕ) (h : HiddenOrder G) (out : PredictedEdges G)
    (ho : out ∈ ((publicGraphPrediction G C).law (fun q => q.answer h)).support) (u v : Fin N) :
    underlyingEdges out.arcs u v ↔ G.Adj u v :=
  (predictAllProgram_covers (publicEdges G) C ∅ h out ho u v).trans (publicEdges_underlying G u v)

theorem publicGraphPrediction_failure {N : ℕ} (G : Input N) [DecidableRel G.Adj]
    (C : ℕ) (h : HiddenOrder G) (hn : 0 < N) :
    eventProbability ((publicGraphPrediction G C).law (fun q => q.answer h))
      (predictionErrorEvent h) ≤ (((N + 1 : ℕ) : ℝ) ^ C)⁻¹ :=
  predictAllProgram_failure (publicEdges G) C ∅ h (by intro e he; simp at he) hn

theorem publicGraphPrediction_queries {N : ℕ} (G : Input N) [DecidableRel G.Adj]
    (C : ℕ) (hn : 0 < N) :
    ((publicGraphPrediction G C).queryCount : ℝ) ≤ (predictionQueryConstant C : ℝ) * fourThirdsScale N :=
  predictAllProgram_queries (publicEdges G) C ∅ hn

end GeneralizedSorting
