import GeneralizedSorting.BalancedPrediction
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exact public-query cardinality changes and the logarithmic compatible-order
potential. Arbitrary extra known arcs may be inserted between charged mistakes;
all such insertions only decrease the same global potential.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

noncomputable def extensionCount {N : ℕ} (Q : Finset (Fin N × Fin N)) : ℕ :=
  Fintype.card (Extension Q)

theorem extensionCount_pos {N : ℕ} (Q : Finset (Fin N × Fin N)) [Nonempty (Extension Q)] :
    0 < extensionCount Q := Fintype.card_pos

theorem extensionCount_mono {N : ℕ} {Q R : Finset (Fin N × Fin N)} (hQR : Q ⊆ R) :
    extensionCount R ≤ extensionCount Q := by
  apply Fintype.card_subtype_mono (Compatible R) (Compatible Q)
  intro rank hr e he
  exact hr e (hQR he)

theorem extensionCount_le {N : ℕ} (Q : Finset (Fin N × Fin N)) : extensionCount Q ≤ N ^ N := by
  have h := Fintype.card_subtype_le (Compatible Q)
  simp only [Fintype.card_perm, Fintype.card_fin] at h
  exact h.trans (Nat.factorial_le_pow N)

def insertedExtensionEquiv {N : ℕ} (Q : Finset (Fin N × Fin N)) (e : Fin N × Fin N) :
    Extension (insert e Q) ≃ {x : Extension Q // x.val e.1 < x.val e.2} where
  toFun x := ⟨⟨x.val, fun f hf => x.property f (mem_insert_of_mem hf)⟩,
    x.property e (mem_insert_self e Q)⟩
  invFun x := ⟨x.val.val, by
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact x.property
    · exact x.val.property f hf⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem extensionCount_insert {N : ℕ} (Q : Finset (Fin N × Fin N)) (e : Fin N × Fin N) :
    extensionCount (insert e Q) = (beforeEvent Q e).card := by
  rw [extensionCount, Fintype.card_congr (insertedExtensionEquiv Q e), Fintype.card_subtype]
  rfl

theorem eventProbability_uniform {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (A : Finset α) : eventProbability (PMF.uniformOfFintype α) A =
      (A.card : ℝ) / Fintype.card α := by
  rw [eventProbability, finiteExpect_uniform]
  simp [div_eq_mul_inv, mul_comm]

theorem extensionCount_balanced_mistake {N : ℕ} (Q R : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (u v : Fin N) (hne : u ≠ v)
    (hbal : (1 / 4 : ℝ) ≤ eventProbability (PMF.uniformOfFintype (Extension Q))
      (beforeEvent Q (u, v))) (hQR : insert (v, u) Q ⊆ R) :
    4 * extensionCount R ≤ 3 * extensionCount Q := by
  have hpos : (0 : ℝ) < extensionCount Q := by exact_mod_cast extensionCount_pos Q
  rw [eventProbability_uniform] at hbal
  change (1 / 4 : ℝ) ≤ ((beforeEvent Q (u, v)).card : ℝ) / extensionCount Q at hbal
  have hb := (le_div_iff₀ hpos).mp hbal
  have hbNat : extensionCount Q ≤ 4 * (beforeEvent Q (u, v)).card := by
    exact_mod_cast (show (extensionCount Q : ℝ) ≤ 4 * ((beforeEvent Q (u, v)).card : ℝ) by linarith)
  have hmono := extensionCount_mono hQR
  rw [extensionCount_insert, beforeEvent_reverse Q u v hne, card_compl] at hmono
  change extensionCount R ≤ extensionCount Q - (beforeEvent Q (u, v)).card at hmono
  have hle : (beforeEvent Q (u, v)).card ≤ extensionCount Q := Finset.card_le_univ _
  omega

theorem extensionCount_prediction_mistake {N : ℕ} (Q R : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (prediction : PairPrediction N) (hbal : BalancedPrediction Q prediction)
    (u v : Fin N) (hne : u ≠ v) (hpred : prediction u v = true)
    (hQR : insert (v, u) Q ⊆ R) : 4 * extensionCount R ≤ 3 * extensionCount Q := by
  apply extensionCount_balanced_mistake Q R u v hne _ hQR
  simpa [hpred] using hbal u v hne

noncomputable def extensionPotential {N : ℕ} (Q : Finset (Fin N × Fin N)) : ℝ :=
  Real.log (extensionCount Q)

theorem extensionPotential_nonneg {N : ℕ} (Q : Finset (Fin N × Fin N)) :
    0 ≤ extensionPotential Q := Real.log_natCast_nonneg _

theorem extensionPotential_le {N : ℕ} (Q : Finset (Fin N × Fin N)) [Nonempty (Extension Q)] :
    extensionPotential Q ≤ (N : ℝ) * Real.log N := by
  have hp : (0 : ℝ) < extensionCount Q := by exact_mod_cast extensionCount_pos Q
  have hle : (extensionCount Q : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast extensionCount_le Q
  simpa [extensionPotential, Real.log_pow] using Real.log_le_log hp hle

theorem extensionPotential_drop {N : ℕ} (Q R : Finset (Fin N × Fin N))
    (hpos : 0 < extensionCount R) (hshrink : 4 * extensionCount R ≤ 3 * extensionCount Q) :
    extensionPotential R + 1 / 4 ≤ extensionPotential Q := by
  have hR : (0 : ℝ) < extensionCount R := by exact_mod_cast hpos
  have hshrinkR : 4 * (extensionCount R : ℝ) ≤ 3 * extensionCount Q := by exact_mod_cast hshrink
  have hQ : (0 : ℝ) < extensionCount Q := by linarith
  have hlog := Real.log_le_log hR
    (show (extensionCount R : ℝ) ≤ (3 / 4 : ℝ) * extensionCount Q by linarith)
  rw [Real.log_mul (by norm_num) (ne_of_gt hQ)] at hlog
  have hc := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
  dsimp [extensionPotential]
  linarith

theorem extensionPotential_telescope {N : ℕ} (Q : ℕ → Finset (Fin N × Fin N)) (steps : ℕ)
    (hpos : ∀ i ≤ steps, 0 < extensionCount (Q i))
    (hshrink : ∀ i < steps, 4 * extensionCount (Q (i + 1)) ≤ 3 * extensionCount (Q i)) :
    extensionPotential (Q steps) + (steps : ℝ) / 4 ≤ extensionPotential (Q 0) := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    have hi := ih (fun i hi => hpos i (by omega)) (fun i hi => hshrink i (by omega))
    have hd := extensionPotential_drop (Q steps) (Q (steps + 1))
      (hpos (steps + 1) (by omega)) (hshrink steps (by omega))
    push_cast
    linarith

theorem balanced_mistake_budget {N : ℕ} (Q : ℕ → Finset (Fin N × Fin N)) (steps : ℕ)
    (hpos : ∀ i ≤ steps, 0 < extensionCount (Q i))
    (hshrink : ∀ i < steps, 4 * extensionCount (Q (i + 1)) ≤ 3 * extensionCount (Q i)) :
    (steps : ℝ) ≤ 4 * (N : ℝ) * Real.log N := by
  haveI : Nonempty (Extension (Q 0)) := Fintype.card_pos_iff.mp (hpos 0 (Nat.zero_le _))
  have ht := extensionPotential_telescope Q steps hpos hshrink
  have hz := extensionPotential_nonneg (Q steps)
  have hu := extensionPotential_le (Q 0)
  linarith

end GeneralizedSorting
