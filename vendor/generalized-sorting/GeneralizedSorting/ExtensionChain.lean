import GeneralizedSorting.AdjacentSwap

/-! Additional finite chain facts: detailed balance, iterated stationarity,
and a polynomial bound on the number of weighted choice labels. These remain
probability specifications until a bounded random-bit implementation is proved.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

theorem extensionChoice_card_le (N : ℕ) :
    Fintype.card (ExtensionChoice N) ≤ 2 * N ^ 3 := by
  simp only [ExtensionChoice, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_fin, Fintype.card_bool]
  have hweight : ∀ k : Fin (N - 1), (k.val + 1) * (N - (k.val + 1)) ≤ N ^ 2 := by
    intro k
    have hfirst : k.val + 1 ≤ N := by omega
    calc
      _ ≤ N * N := Nat.mul_le_mul hfirst (Nat.sub_le _ _)
      _ = _ := (pow_two _).symm
  have hsum := sum_le_sum (s := (univ : Finset (Fin (N - 1)))) (fun k _ => hweight k)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hbound : (N - 1) * N ^ 2 ≤ N * N ^ 2 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  nlinarith

theorem extensionKernel_symmetric {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (x y : Extension Q) :
    extensionKernel Q x y = extensionKernel Q y x := by
  classical
  simp only [extensionKernel, PMF.map_apply]
  apply tsum_congr
  intro c
  have heq : y = extensionStep Q c x ↔ x = extensionStep Q c y := by
    constructor
    · intro h
      rw [h, extensionStep_involutive Q c x]
    · intro h
      rw [h, extensionStep_involutive Q c y]
  rw [heq]

noncomputable def extensionWalk {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] : ℕ → Extension Q → PMF (Extension Q)
  | 0, x => PMF.pure x
  | t + 1, x => (extensionWalk Q t x).bind (extensionKernel Q)

theorem extensionWalk_stationary {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] [Nonempty (Extension Q)] (t : ℕ) :
    (PMF.uniformOfFintype (Extension Q)).bind (extensionWalk Q t) =
      PMF.uniformOfFintype (Extension Q) := by
  induction t with
  | zero => exact PMF.bind_pure _
  | succ t ih =>
    change (PMF.uniformOfFintype (Extension Q)).bind
      (fun x => (extensionWalk Q t x).bind (extensionKernel Q)) = _
    rw [← PMF.bind_bind, ih, extensionKernel_stationary]

theorem extensionKernel_self_support {N : ℕ} (Q : Finset (Fin N × Fin N))
    (hn : 2 ≤ N) [Nonempty (ExtensionChoice N)] (x : Extension Q) :
    x ∈ (extensionKernel Q x).support := by
  apply (PMF.mem_support_map_iff _ _ _).mpr
  refine ⟨extensionChoiceDefault N hn, PMF.mem_support_uniformOfFintype _, ?_⟩
  simp [extensionStep, extensionChoiceDefault]

theorem extensionKernel_adjacent_support {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (x : Extension Q) (k : Fin (N - 1)) :
    adjacentMove Q k x ∈ (extensionKernel Q x).support := by
  have hw : 0 < (k.val + 1) * (N - (k.val + 1)) := Nat.mul_pos (by omega) (by omega)
  let c : ExtensionChoice N := (⟨k, ⟨0, hw⟩⟩, true)
  apply (PMF.mem_support_map_iff _ _ _).mpr
  refine ⟨c, PMF.mem_support_uniformOfFintype _, ?_⟩
  simp [extensionStep, c]

end GeneralizedSorting
