import OptimalSorting.Scales
import OptimalSorting.CrossCost
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Integer phase schedules and the stopped expectation recurrences in Sections 7 and 8. -/
namespace OptimalSorting.Phases
open Dense SampleCount

def L (n : ℕ) := Nat.clog 2 (n+2)
def height (l : ℕ) := Nat.log 2 (Nat.log 2 l)
def denseCount (l : ℕ) := (2*l) ⌈/⌉ B (height l)
def finishCount (l : ℕ) := Nat.clog 2 ((2+l)^3)

theorem two_le_L {n : ℕ} (hn : 2 ≤ n) : 2 ≤ L n := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (n+2)
  change n+2 ≤ 2^(L n) at h
  by_contra! ht
  interval_cases L n <;> norm_num at h <;> omega

theorem root_scale {l : ℕ} (hl : 2 ≤ l) :
    Q (height l) ≤ l ∧ l < Q (height l)^2 := by
  have hu := Nat.log_pos (by decide : 1 < 2) hl
  have ha := Nat.pow_log_le_self 2 hu.ne'
  have hb := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 l)
  have hl' : l ≠ 0 := by omega
  constructor
  · exact (Nat.pow_le_pow_right (by decide) ha).trans (Nat.pow_log_le_self 2 hl')
  · rw [Q, ← pow_mul]
    apply (Nat.log_lt_iff_lt_pow (by decide) hl').mp
    simpa [height,B,pow_succ] using hb

theorem dense_schedule (l : ℕ) :
    2*l ≤ B (height l)*denseCount l ∧ B (height l)*denseCount l ≤ 2*l+B (height l) := by
  let b := B (height l)
  have hb : 0 < b := Nat.two_pow_pos _
  constructor
  · exact (ceilDiv_le_iff_le_mul hb).mp (le_refl (denseCount l))
  · change b*((2*l) ⌈/⌉ b) ≤ 2*l+b
    rw [Nat.ceilDiv_eq_add_pred_div, Nat.mul_comm]
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

theorem dense_power (n : ℕ) : n^2 ≤ (Q (height (L n)))^(denseCount (L n)) := by
  rw [Q, ← pow_mul]
  have hn : n ≤ 2^(L n) := (Nat.le_add_right n 2).trans (Nat.le_pow_clog (by decide) _)
  calc
    n^2 ≤ (2^(L n))^2 := Nat.pow_le_pow_left hn _
    _ = 2^(2*L n) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (dense_schedule _).1

theorem finish_power (l : ℕ) : (2+l)^6 ≤ 4^(finishCount l) := by
  have h : (2+l)^3 ≤ 2^(finishCount l) := Nat.le_pow_clog (by decide) _
  calc
    _ = ((2+l)^3)^2 := by ring
    _ ≤ (2^(finishCount l))^2 := Nat.pow_le_pow_left h _
    _ = (2^2)^(finishCount l) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = _ := rfl

/-- Averaging over the active and skipped histories. Each next value is already the
conditional mean at that history, so the stopping decision may depend on the full past. -/
theorem stopped_step {Ω : Type*} [Fintype Ω] [Nonempty Ω] (active : Ω → Prop)
    (now next : Ω → ℝ) {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) (hn : ∀ w, 0 ≤ now w)
    (ha : ∀ w, active w → next w ≤ now w/q)
    (hs : ∀ w, ¬active w → next w ≤ t) :
    average next ≤ average now/q+t := by
  have hp (w : Ω) : next w ≤ (1/q)*now w + t := by
    by_cases h : active w
    · simpa only [one_div_mul_eq_div] using (ha w h).trans (le_add_of_nonneg_right ht)
    · exact (hs w h).trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (hn w)))
  have h := average_mono _ _ hp
  rw [average_add,average_mul,average_const,one_div_mul_eq_div] at h
  exact h

/-- The invariant retains the exact geometric-series constant, including at a skip. -/
theorem stopped_iterate (f : ℕ → ℝ) (k : ℕ) {q t : ℝ} (hq : 1 < q) (ht : 0 ≤ t)
    (hs : ∀ i < k, f (i+1) ≤ f i/q+t) :
    f k ≤ f 0/q^k + q*t/(q-1) := by
  have hp : 0 < q := by linarith
  have h₁ : q-1 ≠ 0 := by linarith
  induction k with
  | zero => simp; exact div_nonneg (mul_nonneg hp.le ht) (by linarith)
  | succ k ih =>
    have h := ih fun i hi => hs i (Nat.lt_succ_of_lt hi)
    refine (hs k (by omega)).trans ((add_le_add_right (div_le_div_of_nonneg_right h hp.le) t).trans_eq ?_)
    rw [pow_succ]; field_simp; ring

theorem dense_pending (n : ℕ) (f : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) (h₀ : f 0 ≤ (n:ℝ)^2)
    (hs : ∀ i < denseCount (L n), f (i+1) ≤ f i/Q (height (L n))+t) :
    f (denseCount (L n)) ≤ 1+2*t := by
  let q : ℝ := Q (height (L n))
  have hqn : 2 ≤ Q (height (L n)) := by
    exact Nat.le_pow (by exact Nat.two_pow_pos _)
  have hq : 2 ≤ q := by dsimp only [q]; exact_mod_cast hqn
  have hpos : 0 < q := by linarith
  have hpow : (n:ℝ)^2 ≤ q^(denseCount (L n)) := by dsimp only [q]; exact_mod_cast dense_power n
  have hfirst := (div_le_one (pow_pos hpos _)).mpr (h₀.trans hpow)
  have hsecond : q*t/(q-1) ≤ 2*t := (div_le_iff₀ (by linarith)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_right hq ht])
  exact (stopped_iterate f _ (by linarith : 1 < q) ht hs).trans (add_le_add hfirst hsecond)

theorem finishing_pending (l : ℕ) (g : ℕ → ℝ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (h₀ : g 0 ≤ a*(2+(l:ℝ))^6)
    (hs : ∀ i < finishCount l, g (i+1) ≤ g i/4+t) :
    g (finishCount l) ≤ a+4*t/3 := by
  have hpow : (2+(l:ℝ))^6 ≤ (4:ℝ)^(finishCount l) := by exact_mod_cast finish_power l
  have hfirst := (div_le_iff₀ (by positivity : 0 < (4:ℝ)^(finishCount l))).mpr
    (h₀.trans (mul_le_mul_of_nonneg_left hpow ha))
  have h := stopped_iterate g _ (by norm_num : (1:ℝ) < 4) ht hs
  norm_num at h
  linarith

end OptimalSorting.Phases
