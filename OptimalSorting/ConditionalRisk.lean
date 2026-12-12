import OptimalSorting.SampleCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

namespace OptimalSorting.SampleCount
open Finset Real

/-- A finite uniform expectation (the empty population receives weight zero). -/
noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := (∑ a, f a) / Fintype.card α

def missed (g : Search) (E : Finset ℕ) {m : ℕ} (K : ℕ) (w : Tape m E) : ℕ :=
  if (g.selected (observed E w)).card ≤ K then E.card - (output g E w).card else 0

theorem uniform_split {α : Type*} [Fintype α] (f : α → ℝ) (bound z : ℝ)
    (hf : ∀ a, f a ≤ bound) (hz : 0 ≤ z) (A : Finset α)
    (hA : ∀ a, a ∉ A → f a ≤ z) :
    average f ≤ z + bound * (A.card / (Fintype.card α : ℝ)) := by
  classical
  by_cases hc : Fintype.card α = 0
  · simp [average, hc, hz]
  have hsum := Finset.sum_le_sum (s := (univ : Finset α)) (g := fun a => z + if a ∈ A then bound else 0)
    (fun a _ => show f a ≤ _ by
      by_cases ha : a ∈ A <;> simp [ha] <;> first | linarith [hf a] | exact hA a ha)
  simp [Finset.sum_add_distrib, Finset.sum_ite_mem, nsmul_eq_mul] at hsum
  rw [average, div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card α)]
  field_simp [hc] at *
  linarith

/-- Bounding the number of descriptions by (4em/k)^k retains dependence on m/k. -/
theorem log_descriptions {m k : ℕ} (hk : 0 < k) (hm : k ≤ m) :
    log ((m.choose k : ℝ) * 4^k) ≤ k * (1 + log (4 * m / k)) := by
  have hk' : (0 : ℝ) < k := by positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast (hk.trans_le hm)
  have hch : 0 < m.choose k := Nat.choose_pos hm
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have he := Real.pow_div_factorial_le_exp k hk'.le k
  have hchoose := Nat.choose_le_pow_div (α := ℝ) k m
  have hpos : 0 < (4 * m / (k : ℝ)) := by positivity
  have hcount : (m.choose k : ℝ) * 4^k ≤ Real.exp k * (4 * m / (k : ℝ))^k := calc
    _ ≤ ((m : ℝ)^k / k.factorial) * 4^k := by gcongr
    _ = ((k : ℝ)^k / k.factorial) * (4 * m / (k : ℝ))^k := by
      rw [div_pow, mul_pow]; field_simp
    _ ≤ _ := by gcongr
  have hlog := Real.log_le_log (by positivity) hcount
  rw [Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ hpos.ne'), Real.log_exp, Real.log_pow] at hlog
  linarith

/-- Conditional risk on exactly m witnesses. The exceptional small-cover tapes have
probability at most 1/m at the chosen threshold, so no integration step is needed. -/
theorem conditional_missed_bound (g : Search) (E : Finset ℕ) {m : ℕ}
    (leftRank rightRank : ℕ → ℕ)
    (hbad : ∀ i ∈ E, rightRank (g.col i) < leftRank (g.row i))
    (hgood : ∀ u y, u ∈ g.good y → leftRank u < rightRank y)
    (hreal : ∀ i ∈ E, g.row i ∈ g.neighbors (g.col i))
    (K : ℕ) (hK : 0 < K) (hm : 4*K ≤ m) :
    average (fun w : Tape m E => (missed g E K w : ℝ)) ≤
      E.card * ((Real.log m + (2*K : ℕ) * (1 + Real.log (4*m / (2*K : ℝ)))) /
        (m - (2*K : ℕ) : ℝ) + 1/(m : ℝ)) := by
  let k := 2*K
  have hk : 0 < k := by dsimp [k]; omega
  have hkm : k < m := by dsimp [k]; omega
  have hm' : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by positivity
  have hkR : (0 : ℝ) < k := by positivity
  have hd : 0 < m-k := by omega
  have hdR : 0 < (m : ℝ) - k := by exact sub_pos.mpr (by exact_mod_cast hkm)
  have hnk : ((m-k : ℕ) : ℝ) = m-k := Nat.cast_sub hkm.le
  let M : ℝ := (m.choose k : ℝ) * 4^k
  have hch := Nat.choose_pos hkm.le
  have hM : 0 < M := by dsimp [M]; positivity
  have hone : 1 ≤ M := by
    have h : 1 ≤ m.choose k * 4^k := Nat.one_le_iff_ne_zero.mpr (by positivity)
    dsimp [M]; exact_mod_cast h
  let z := (log m + log M) / ((m : ℝ)-k)
  have hz : 0 ≤ z := div_nonneg (add_nonneg (Real.log_nonneg (by exact_mod_cast hm'))
    (Real.log_nonneg hone)) hdR.le
  let V : ℝ := E.card
  have hV : 0 ≤ V := by positivity
  have hmiss (w : Tape m E) : (missed g E K w : ℝ) ≤ V := by
    dsimp [missed, V]; split <;> norm_cast <;> omega
  have result : average (fun w : Tape m E => (missed g E K w : ℝ)) ≤ V*(z+1/m) := by
    by_cases ht : 1 ≤ z
    · have := uniform_split (fun w : Tape m E => (missed g E K w : ℝ)) V V hmiss hV ∅
        (fun w _ => hmiss w)
      simp only [Finset.card_empty, Nat.cast_zero, zero_div, mul_zero, add_zero] at this
      exact this.trans (by nlinarith [div_nonneg (by norm_num : (0:ℝ) ≤ 1) hmR.le,
        mul_le_mul_of_nonneg_left ht hV, mul_nonneg hV (by positivity : 0 ≤ 1/(m:ℝ))])
    · by_cases hzero : E.card = 0
      · simp [average, V, hzero, Nat.ne_of_gt hm']
      have hVp : 0 < V := by dsimp [V]; positivity
      let b := ⌊V*(1-z)⌋₊
      have hb : (b : ℝ) ≤ V * (1-z) := Nat.floor_le (mul_nonneg hV (by linarith))
      let A := univ.filter fun w : Tape m E =>
        (g.selected (observed E w)).card ≤ K ∧ (output g E w).card ≤ b
      have hA (w : Tape m E) (hw : w ∉ A) : (missed g E K w : ℝ) ≤ V*z := by
        simp only [missed]
        split
        next hs =>
          have hnot : ¬ (output g E w).card ≤ b :=
            fun hc => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs,hc⟩)
          have ha : V*(1-z) < (output g E w).card :=
            (Nat.lt_of_floor_lt (Nat.lt_of_not_ge hnot))
          have hout : (output g E w).card ≤ E.card := by simpa using (output g E w).card_le_univ
          rw [Nat.cast_sub hout]; dsimp [V] at *; linarith
        next => simp [mul_nonneg hV hz]
      have hn := search_tail_count g E leftRank rightRank hbad hgood hreal K b hkm.le
      have hn' : (A.card : ℝ) ≤ M * V^k * (b : ℝ)^(m-k) := by
        dsimp only [A, M, V, k]; exact_mod_cast hn
      have hratio : (A.card : ℝ) / Fintype.card (Tape m E) ≤ 1/(m : ℝ) := calc
        _ = A.card / V^m := by simp [Tape, V]
        _ ≤ (M * V^k * (b : ℝ)^(m-k)) / V^m := by gcongr
        _ = M * ((b : ℝ)/V)^(m-k) := by
          have hep : V^m = V^k * V^(m-k) := by rw [← pow_add]; congr 1; omega
          rw [hep, div_pow]; field_simp
        _ ≤ M * (exp (-z))^(m-k) := by
          have ha : (b : ℝ)/V ≤ 1-z := (div_le_iff₀ hVp).mpr (by linarith)
          have hb' := Real.add_one_le_exp (-z)
          gcongr
          linarith
        _ = 1/(m : ℝ) := by
          rw [← Real.exp_nat_mul, hnk]
          have he : ((m : ℝ)-k)*(-z) = -(log M + log m) := by dsimp [z]; field_simp; ring
          rw [he, Real.exp_neg, Real.exp_add, Real.exp_log hM, Real.exp_log hmR]
          field_simp
      have hh := uniform_split (fun w : Tape m E => (missed g E K w : ℝ)) V (V*z)
        hmiss (mul_nonneg hV hz) A hA
      nlinarith [mul_le_mul_of_nonneg_left hratio hV]
  have hlog := log_descriptions hk hkm.le
  apply result.trans
  change V*(z+1/(m:ℝ)) ≤ V*((log m + k*(1+log (4*m/(2*K : ℝ)))) / ((m:ℝ)-k)+1/m)
  have hcast : (k : ℝ) = 2*(K : ℝ) := by simp [k]
  dsimp only [z]
  rw [← hcast]
  gcongr

end OptimalSorting.SampleCount
