import GeneralizedSorting.MergePredictions

/-! Public capped outer reduction. A cardinality guard enforces halving on
continued branches, so all-branch query bounds do not assume random success.
The final residual is retained for terminal learning.
-/

namespace GeneralizedSorting

open Finset

def reduceStop {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (Q : Finset (Fin N × Fin N)) : ReduceOutput G :=
  ⟨Q, restrictPredicted entry ∅, entry, true⟩

def reduceJoin {N : ℕ} {G : Input N} (first last : ReduceOutput G) : ReduceOutput G :=
  ⟨last.known, mergePredicted first.predicted last.predicted, last.leftover, last.finished⟩

def reduceRounds {N : ℕ} {G : Input N} (M accuracy : ℕ) :
    ℕ → PredictedEdges G → Finset (Fin N × Fin N) → QueryProgram G (ReduceOutput G)
  | fuel, entry, Q =>
    if entry.arcs.card ≤ M then .ret (reduceStop entry Q)
    else match fuel with
    | 0 => .ret (reduceAbort entry Q)
    | fuel + 1 => (reduceProgram entry accuracy Q).bind (fun out =>
        if out.finished = true ∧ 2 * out.leftover.arcs.card ≤ entry.arcs.card then
          (reduceRounds M accuracy fuel out.leftover out.known).map (reduceJoin out)
        else .ret { out with finished := false })

def ReductionGood {N : ℕ} {G : Input N} (entry : PredictedEdges G) (h : HiddenOrder G)
    (M fuel : ℕ) (out : ReduceOutput G) : Prop :=
  ReduceValid entry h out ∧ out.finished = true ∧ out.leftover.arcs.card ≤ M ∧
    (arcErrors h out.predicted.arcs).card ≤ N * fuel

noncomputable def reductionFailure {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (h : HiddenOrder G) (M fuel : ℕ) : Finset (ReduceOutput G) := by
  classical
  exact univ.filter (fun s => ¬ReductionGood entry h M fuel s)

def reductionFuel (N : ℕ) : ℕ := 2 * Nat.clog 2 (N + 1)

theorem reductionFuel_suffices {N : ℕ} (P : Finset (Fin N × Fin N))
    (M : ℕ) (hM : 0 < M) : P.card ≤ 2 ^ reductionFuel N * M := by
  have hp := Nat.le_pow_clog (by decide : 1 < 2) (N + 1)
  have hN : N ≤ 2 ^ Nat.clog 2 (N + 1) := by omega
  have hsq := Nat.pow_le_pow_left hN 2
  have hb : P.card ≤ 2 ^ reductionFuel N := by
    apply (arcSet_card_le_square P).trans
    simpa [reductionFuel, ← pow_mul, Nat.mul_comm] using hsq
  exact hb.trans (Nat.le_mul_of_pos_right _ hM)

end GeneralizedSorting
