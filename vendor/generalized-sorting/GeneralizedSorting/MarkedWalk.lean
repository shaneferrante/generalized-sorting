import GeneralizedSorting.RecordMoment
import GeneralizedSorting.TestSupport

/-! Adaptive marked transitions and exponential moments. The invariant and
one-step moment premise remain explicit; no independence across adaptive states
is assumed. -/

namespace GeneralizedSorting
open Finset

def markCount {n : ℕ} (mark : Bool) (k : Fin (n + 1)) : Fin (n + 2) :=
  if mark then k.succ else k.castSucc

noncomputable def markedWalk {α : Type*} (kernel : α → PMF (α × Bool)) :
    (fuel : ℕ) → α → PMF (α × Fin (fuel + 1))
  | 0, s => PMF.pure (s, 0)
  | fuel + 1, s => (kernel s).bind (fun mid =>
      (markedWalk kernel fuel mid.1).map (fun out => (out.1, markCount mid.2 out.2)))

theorem markedWalk_support {α : Type*} (kernel : α → PMF (α × Bool)) (I : α → Prop)
    (hI : ∀ s, I s → ∀ out ∈ (kernel s).support, I out.1) (fuel : ℕ) (s : α) (hs : I s)
    (out : α × Fin (fuel + 1)) (ho : out ∈ (markedWalk kernel fuel s).support) : I out.1 := by
  induction fuel generalizing s with
  | zero =>
    rw [markedWalk, PMF.support_pure, Set.mem_singleton_iff] at ho
    simpa [ho] using hs
  | succ fuel ih =>
    rw [markedWalk] at ho
    obtain ⟨mid, hm, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    obtain ⟨last, hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
    exact ih mid.1 (hI s hs mid hm) last hl

theorem markCount_power {n : ℕ} (mark : Bool) (k : Fin (n + 1)) :
    (2 : ℝ) ^ (markCount mark k).val = (if mark then 2 else 1) * 2 ^ k.val := by
  cases mark <;> simp [markCount, pow_succ, mul_comm]

/-- A one-step weighted drift inequality composes through arbitrarily adaptive
state-dependent kernels. The final state potential remains in the moment. -/
theorem markedWalk_weighted_moment {α : Type*} [Fintype α]
    (kernel : α → PMF (α × Bool)) (I : α → Prop) (V : α → ℝ)
    (hI : ∀ s, I s → ∀ out ∈ (kernel s).support, I out.1)
    (hV : ∀ s, I s → finiteExpect (kernel s)
      (fun out => (if out.2 then 2 else 1) * V out.1) ≤ V s)
    (fuel : ℕ) (s : α) (hs : I s) :
    finiteExpect (markedWalk kernel fuel s) (fun out => (2 : ℝ) ^ out.2.val * V out.1) ≤ V s := by
  induction fuel generalizing s with
  | zero => simp [markedWalk, finiteExpect_pure]
  | succ fuel ih =>
    rw [markedWalk, finiteExpect_bind]
    calc
      _ ≤ finiteExpect (kernel s) (fun mid => (if mid.2 then 2 else 1) * V mid.1) := by
        apply finiteExpect_mono_support
        intro mid hm
        rw [finiteExpect_map]
        simp only [markCount_power, mul_assoc]
        rw [finiteExpect_mul_const]
        apply mul_le_mul_of_nonneg_left (ih mid.1 (hI s hs mid hm))
        cases mid.2 <;> norm_num
      _ ≤ _ := hV s hs

theorem markedWalk_moment {α : Type*} [Fintype α]
    (kernel : α → PMF (α × Bool)) (I : α → Prop) (V : α → ℝ)
    (hI : ∀ s, I s → ∀ out ∈ (kernel s).support, I out.1)
    (hV : ∀ s, I s → finiteExpect (kernel s)
      (fun out => (if out.2 then 2 else 1) * V out.1) ≤ V s)
    (hpos : ∀ s, I s → 1 ≤ V s) (fuel : ℕ) (s : α) (hs : I s) :
    finiteExpect (markedWalk kernel fuel s) (fun out => (2 : ℝ) ^ out.2.val) ≤ V s := by
  apply le_trans ?_ (markedWalk_weighted_moment kernel I V hI hV fuel s hs)
  apply finiteExpect_mono_support
  intro out ho
  have hp := hpos out.1 (markedWalk_support kernel I hI fuel s hs out ho)
  have hn : 0 ≤ (2 : ℝ) ^ out.2.val := by positivity
  nlinarith

theorem markedWalk_tail {α : Type*} [Fintype α] [DecidableEq α]
    (kernel : α → PMF (α × Bool)) (I : α → Prop) (V : α → ℝ)
    (hI : ∀ s, I s → ∀ out ∈ (kernel s).support, I out.1)
    (hV : ∀ s, I s → finiteExpect (kernel s)
      (fun out => (if out.2 then 2 else 1) * V out.1) ≤ V s)
    (hpos : ∀ s, I s → 1 ≤ V s) (fuel R : ℕ) (s : α) (hs : I s) :
    eventProbability (markedWalk kernel fuel s) (univ.filter (fun out => R ≤ out.2.val)) ≤
      V s / (2 : ℝ) ^ R :=
  exponential_count_tail _ _ R (V s) (markedWalk_moment kernel I V hI hV hpos fuel s hs)

end GeneralizedSorting
