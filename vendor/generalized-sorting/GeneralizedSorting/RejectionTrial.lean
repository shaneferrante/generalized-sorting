import GeneralizedSorting.FairBits
import Mathlib.Data.Nat.Log

/-! A single bounded fair-bit trial for a uniform integer below m.
Values outside the range return none, which will receive a bounded retry cap.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators ENNReal

def acceptBelow (m : ℕ) {B : ℕ} (z : Fin B) : Option (Fin m) :=
  if h : z.val < m then some ⟨z.val, h⟩ else none

theorem acceptBelow_some_iff (m B : ℕ) (hm : m ≤ B) (a : Fin m) (z : Fin B) :
    some a = acceptBelow m z ↔ z = ⟨a.val, lt_of_lt_of_le a.isLt hm⟩ := by
  unfold acceptBelow
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff]
    omega
  · simp only [false_iff]
    intro heq
    have hv := congrArg Fin.val heq
    change z.val = a.val at hv
    have ha := a.isLt
    omega

theorem uniform_acceptBelow_some (m B : ℕ) [NeZero B] (hm : m ≤ B) (a : Fin m) :
    ((PMF.uniformOfFintype (Fin B)).map (acceptBelow m)) (some a) = (B : ℝ≥0∞)⁻¹ := by
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_fin]
  simp_rw [acceptBelow_some_iff m B hm a]
  simp

def rejectionBits (m : ℕ) : ℕ := Nat.clog 2 m

def rejectionRange (m : ℕ) : ℕ := 2 ^ rejectionBits m

theorem rejectionRange_pos (m : ℕ) : 0 < rejectionRange m := by
  exact pow_pos (by decide) _

instance rejectionRange_neZero (m : ℕ) : NeZero (rejectionRange m) :=
  ⟨Nat.ne_of_gt (rejectionRange_pos m)⟩

theorem le_rejectionRange (m : ℕ) : m ≤ rejectionRange m :=
  Nat.le_pow_clog (by decide) m

theorem rejectionRange_le_twice (m : ℕ) (hm : 0 < m) : rejectionRange m ≤ 2 * m := by
  by_cases h1 : m = 1
  · subst m
    simp [rejectionRange, rejectionBits]
  have hlarge : 1 < m := by omega
  have hlog : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) hlarge
  have hpow := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hlarge
  have he : (Nat.clog 2 m).pred + 1 = Nat.clog 2 m := Nat.succ_pred_eq_of_pos hlog
  unfold rejectionRange rejectionBits
  rw [← he, pow_succ]
  omega

noncomputable def rejectionTrial (m : ℕ) : PMF (Option (Fin m)) :=
  (fairBits (rejectionBits m)).map (fun digits => acceptBelow m (binaryValue digits))

theorem rejectionTrial_eq (m : ℕ) : rejectionTrial m =
    (PMF.uniformOfFintype (Fin (rejectionRange m))).map (acceptBelow m) := by
  change (fairBits (rejectionBits m)).map ((acceptBelow m) ∘ binaryValue) = _
  rw [← PMF.map_comp, fairBits_binary_uniform]
  rfl

theorem rejectionTrial_some (m : ℕ) (a : Fin m) :
    rejectionTrial m (some a) = (rejectionRange m : ℝ≥0∞)⁻¹ := by
  letI : NeZero (rejectionRange m) := ⟨Nat.ne_of_gt (rejectionRange_pos m)⟩
  rw [rejectionTrial_eq]
  exact uniform_acceptBelow_some m _ (le_rejectionRange m) a

theorem rejectionTrial_none_real (m : ℕ) :
    (rejectionTrial m none).toReal = 1 - (m : ℝ) * (rejectionRange m : ℝ)⁻¹ := by
  have h := sum_pmf_toReal (rejectionTrial m)
  rw [Fintype.sum_option] at h
  simp only [rejectionTrial_some, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

theorem rejectionTrial_failure_le_half (m : ℕ) (hm : 0 < m) :
    (rejectionTrial m none).toReal ≤ (1 : ℝ) / 2 := by
  rw [rejectionTrial_none_real]
  have hpos : (0 : ℝ) < rejectionRange m := by exact_mod_cast rejectionRange_pos m
  have hb : (rejectionRange m : ℝ) ≤ 2 * m := by exact_mod_cast rejectionRange_le_twice m hm
  have hid : (rejectionRange m : ℝ) * (rejectionRange m : ℝ)⁻¹ = 1 :=
    mul_inv_cancel₀ (ne_of_gt hpos)
  have hi := mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr (le_of_lt hpos))
  nlinarith

end GeneralizedSorting
