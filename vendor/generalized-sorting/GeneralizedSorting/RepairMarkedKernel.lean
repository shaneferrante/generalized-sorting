import GeneralizedSorting.RepairStepMoment
import GeneralizedSorting.MarkedWalk

namespace GeneralizedSorting
open Finset

def RepairOptionReachable {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) : Option (RepairState N) → Prop
  | none => True
  | some s => RepairReachable P h trials s

noncomputable def repairOptionPotential {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (u : Fin N) : Option (RepairState N) → ℝ
  | none => 0
  | some s => repairRecordPotential P h s u

noncomputable def repairMarkedKernel {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (u : Fin N) :
    Option (RepairState N) → PMF (Option (RepairState N) × Bool)
  | none => PMF.pure (none, false)
  | some s => if s.processed = univ then PMF.pure (some s, false)
    else ((repairStep P trials s).law (fun q => q.answer h)).map
      (fun out => (out, out.elim false (fun t => repairMark s t u)))

theorem repairMarkedKernel_reachable {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (u : Fin N) (s : Option (RepairState N))
    (hs : RepairOptionReachable P h trials s) (out : Option (RepairState N) × Bool)
    (ho : out ∈ (repairMarkedKernel P h trials u s).support) : RepairOptionReachable P h trials out.1 := by
  cases s with
  | none =>
    simp only [repairMarkedKernel, PMF.support_pure, Set.mem_singleton_iff] at ho
    simp [ho, RepairOptionReachable]
  | some s =>
    simp only [repairMarkedKernel] at ho
    split at ho
    next he =>
      simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
      simpa [ho] using hs
    next he =>
      obtain ⟨next, hn, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
      cases next with
      | none => trivial
      | some next => exact RepairReachable.step hs hn

/-- The genuine repair kernel satisfies the adaptive weighted moment premise.
Abort has potential zero and finished executions are absorbing. -/
theorem repairMarkedKernel_moment {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (u : Fin N)
    (hcover : ∀ v w, G.Adj v w → underlyingEdges P.arcs v w)
    (s : Option (RepairState N)) (hs : RepairOptionReachable P h trials s) :
    finiteExpect (repairMarkedKernel P h trials u s)
      (fun out => (if out.2 then 2 else 1) * repairOptionPotential P h u out.1) ≤
      repairOptionPotential P h u s := by
  cases s with
  | none => simp [repairMarkedKernel, repairOptionPotential, finiteExpect_pure]
  | some s =>
    simp only [repairMarkedKernel]
    split
    next he => simp [repairOptionPotential, finiteExpect_pure]
    next he =>
      rw [finiteExpect_map]
      have hb := repairStep_moment hs hcover u
      convert hb using 1
      apply congrArg (finiteExpect _)
      funext out
      cases out <;> simp [repairOptionPotential, repairWeight]

theorem repairMarkedWalk_moment {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel : ℕ) (u : Fin N)
    (hcover : ∀ v w, G.Adj v w → underlyingEdges P.arcs v w) :
    finiteExpect (markedWalk (repairMarkedKernel P h trials u) fuel (some (repairInitial P)))
      (fun out => (2 : ℝ) ^ out.2.val * repairOptionPotential P h u out.1) ≤
      repairRecordPotential P h (repairInitial P) u := by
  exact markedWalk_weighted_moment (repairMarkedKernel P h trials u)
    (RepairOptionReachable P h trials) (repairOptionPotential P h u)
    (repairMarkedKernel_reachable P h trials u) (repairMarkedKernel_moment P h trials u hcover)
    fuel (some (repairInitial P)) RepairReachable.initial

/-- Successful-prefix certificate-count tail. Sampling abort paths are assigned
zero potential, and therefore are excluded from this tail event explicitly. -/
theorem repairMarkedWalk_tail {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel R : ℕ) (u : Fin N)
    (hcover : ∀ v w, G.Adj v w → underlyingEdges P.arcs v w) :
    eventProbability (markedWalk (repairMarkedKernel P h trials u) fuel (some (repairInitial P)))
      (univ.filter (fun out => out.1.isSome ∧ R ≤ out.2.val)) ≤
      ((N + 1 : ℕ) * (N ^ 2 + 1) : ℝ) / (2 : ℝ) ^ R := by
  let p := markedWalk (repairMarkedKernel P h trials u) fuel (some (repairInitial P))
  have hm := (repairMarkedWalk_moment P h trials fuel u hcover).trans
    (show (repairRecordPotential P h (repairInitial P) u : ℝ) ≤ (N + 1) * (N ^ 2 + 1) by
      exact_mod_cast repairRecordPotential_bound P h (repairInitial P) u)
  have hp : 0 < (2 : ℝ) ^ R := by positivity
  apply (le_div_iff₀ hp).mpr
  have hb : finiteExpect p (fun out => (2 : ℝ) ^ R *
      (if out ∈ univ.filter (fun out => out.1.isSome ∧ R ≤ out.2.val) then 1 else 0)) ≤
      finiteExpect p (fun out => (2 : ℝ) ^ out.2.val * repairOptionPotential P h u out.1) := by
    apply finiteExpect_mono
    intro out
    cases he : out.1 with
    | none => simp [he, repairOptionPotential]
    | some s =>
      have hpos : (1 : ℝ) ≤ repairRecordPotential P h s u := by
        exact_mod_cast repairRecordPotential_pos P h s u
      by_cases hc : R ≤ out.2.val
      · simp only [mem_filter, mem_univ, he, Option.isSome_some, hc, and_self, if_true, mul_one, repairOptionPotential]
        have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc
        have hn : 0 ≤ (2 : ℝ) ^ out.2.val := by positivity
        nlinarith
      · simp [he, hc, repairOptionPotential]
  rw [finiteExpect_mul_const] at hb
  simpa only [eventProbability, p, mul_comm, Nat.cast_add, Nat.cast_one] using hb.trans hm

end GeneralizedSorting
