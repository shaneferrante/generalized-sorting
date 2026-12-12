import GeneralizedSorting.PaddedPrediction
import GeneralizedSorting.EncodedSamplerEvent

namespace GeneralizedSorting.RandomRAM

theorem predictionData_flat {N : ℕ} (prediction : PairPrediction N) :
    predictionData prediction = Machine.Data.list (List.ofFn (fun i : Fin (N * N) =>
      Machine.Data.bit (prediction (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))) := by
  unfold predictionData
  apply congrArg Machine.Data.list
  symm
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext u
  apply congrArg List.ofFn
  funext v
  have hi : (⟨u.val * N + v.val, by
      have hu := Nat.mul_le_mul_right N u.isLt
      nlinarith [v.isLt]⟩ : Fin (N * N)) = finProdFinEquiv (u, v) := by
    apply Fin.ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  simp only [hi, Equiv.symm_apply_apply]

theorem predictionData_lookup {N : ℕ} (prediction : PairPrediction N) (u v : Fin N) :
    ((List.ofFn (fun i : Fin (N * N) =>
      Machine.Data.bit (prediction (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)))[(graphIndex u v).val]?).getD .nil =
      Machine.Data.bit (prediction u v) := by
  rw [List.getElem?_ofFn, dif_pos (graphIndex u v).isLt]
  change Machine.Data.bit (prediction (finProdFinEquiv.symm (graphIndex u v)).1
    (finProdFinEquiv.symm (graphIndex u v)).2) = _
  simp only [graphIndex, Equiv.symm_apply_apply]

theorem predictionData_injective {N : ℕ} : Function.Injective (@predictionData N) := by
  intro p q hpq
  rw [predictionData_flat, predictionData_flat] at hpq
  have hlist := Machine.Data.list_injective hpq
  funext u v
  have hh := congrArg (fun xs : List Machine.Data => (xs[(graphIndex u v).val]?).getD .nil) hlist
  simp only [predictionData_lookup] at hh
  cases hp : p u v <;> cases hq : q u v <;> simp_all [Machine.Data.bit]

open scoped BigOperators

noncomputable def encodedPredictionEvent {N : ℕ} (law : PMF Machine.Data) (A : Finset (PairPrediction N)) : ℝ :=
  ∑ prediction ∈ A, (law (predictionData prediction)).toReal

theorem encodedPredictionEvent_map {N : ℕ} (law : PMF (PairPrediction N)) (A : Finset (PairPrediction N)) :
    encodedPredictionEvent (law.map predictionData) A = eventProbability law A := by
  classical
  have heq (p q : PairPrediction N) : predictionData p = predictionData q ↔ p = q := predictionData_injective.eq_iff
  simp only [encodedPredictionEvent, PMF.map_apply, heq, tsum_fintype]
  simp [eventProbability, finiteExpect, Finset.sum_ite_mem]

end GeneralizedSorting.RandomRAM
