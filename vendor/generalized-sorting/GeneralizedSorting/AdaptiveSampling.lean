import GeneralizedSorting.PredictionProgram

/-! A genuine adaptive draw/update program and its failure tracking analysis.
The tracking bit is an analysis device and need not be computed by the program.
The union bound uses conditional one-step guarantees for every reachable state,
not independence between successive adaptive invocations.
-/

namespace GeneralizedSorting

open Finset

noncomputable def observationKernel {σ α : Type*} (draw : σ → PMF α) (update : σ → α → σ)
    (s : σ) : PMF σ := (draw s).map (update s)

noncomputable def trackedKernel {σ α : Type*} (draw : σ → PMF α) (update : σ → α → σ)
    (bad : σ → α → Bool) (s : σ × Bool) : PMF (σ × Bool) :=
  (draw s.1).map (fun a => (update s.1 a, s.2 || bad s.1 a))

theorem trackedKernel_marginal {σ α : Type*} (draw : σ → PMF α) (update : σ → α → σ)
    (bad : σ → α → Bool) (s : σ × Bool) :
    (trackedKernel draw update bad s).map Prod.fst = observationKernel draw update s.1 := by
  rw [trackedKernel, PMF.map_comp]
  rfl

theorem trackedWalk_marginal {σ α : Type*} (draw : σ → PMF α) (update : σ → α → σ)
    (bad : σ → α → Bool) (steps : ℕ) (s : σ) :
    (kernelWalk (trackedKernel draw update bad) steps (s, false)).map Prod.fst =
      kernelWalk (observationKernel draw update) steps s :=
  kernelWalk_map _ _ Prod.fst (trackedKernel_marginal draw update bad) steps (s, false)

theorem kernelWalk_additive_bound {σ : Type*} [Fintype σ]
    (K : σ → PMF σ) (f : σ → ℝ) (δ : ℝ)
    (hstep : ∀ s, finiteExpect (K s) f ≤ f s + δ) (steps : ℕ) (s : σ) :
    finiteExpect (kernelWalk K steps s) f ≤ f s + (steps : ℝ) * δ := by
  induction steps with
  | zero => simp [kernelWalk, finiteExpect_pure]
  | succ steps ih =>
    rw [kernelWalk, finiteExpect_bind]
    have hm := finiteExpect_mono (kernelWalk K steps s) hstep
    rw [finiteExpect_add, finiteExpect_const] at hm
    push_cast
    linarith

def flagEvent (σ : Type*) [Fintype σ] : Finset (σ × Bool) :=
  Finset.univ.filter (fun s => s.2 = true)

theorem trackedWalk_failure {σ α : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] (draw : σ → PMF α) (update : σ → α → σ)
    (bad : σ → α → Bool) (δ : ℝ) (hδ : 0 ≤ δ)
    (hfailure : ∀ s, eventProbability (draw s) (Finset.univ.filter (fun a => bad s a = true)) ≤ δ)
    (steps : ℕ) (s : σ) :
    eventProbability (kernelWalk (trackedKernel draw update bad) steps (s, false)) (flagEvent σ) ≤
      (steps : ℝ) * δ := by
  have hstep : ∀ sb, finiteExpect (trackedKernel draw update bad sb)
      (fun sb => if sb.2 then (1 : ℝ) else 0) ≤ (if sb.2 then 1 else 0) + δ := by
    intro sb
    rw [trackedKernel, finiteExpect_map]
    cases hb : sb.2
    · simpa [hb, eventProbability] using hfailure sb.1
    · simpa [hb, finiteExpect_const] using hδ
  have h := kernelWalk_additive_bound (trackedKernel draw update bad)
    (fun sb => if sb.2 then (1 : ℝ) else 0) δ hstep steps (s, false)
  simpa [eventProbability, flagEvent] using h

def adaptiveProgram {σ α : Type*} (draw : σ → BitProgram α) (update : σ → α → σ) :
    ℕ → σ → BitProgram σ
  | 0, s => .ret s
  | steps + 1, s => (draw s).bind (fun a => adaptiveProgram draw update steps (update s a))

theorem adaptiveProgram_law {σ α : Type*} (draw : σ → BitProgram α) (update : σ → α → σ)
    (steps : ℕ) (s : σ) : (adaptiveProgram draw update steps s).law =
      kernelWalk (observationKernel (fun s => (draw s).law) update) steps s := by
  induction steps generalizing s with
  | zero => rfl
  | succ steps ih =>
    rw [adaptiveProgram, BitProgram.law_bind, kernelWalk_succ_first, observationKernel, PMF.bind_map]
    simp_rw [ih]
    rfl

theorem adaptiveProgram_bits {σ α : Type*} (draw : σ → BitProgram α) (update : σ → α → σ)
    (B : ℕ) (hB : ∀ s, (draw s).bitCount ≤ B) (steps : ℕ) (s : σ) :
    (adaptiveProgram draw update steps s).bitCount ≤ steps * B := by
  induction steps generalizing s with
  | zero => simp [adaptiveProgram, BitProgram.bitCount]
  | succ steps ih =>
    rw [adaptiveProgram]
    have h := (draw s).bind_bits_le (fun a => adaptiveProgram draw update steps (update s a))
      (steps * B) (fun a => ih (update s a))
    have hb := hB s
    nlinarith

end GeneralizedSorting
