import GeneralizedSorting.RepairStepProgress
import GeneralizedSorting.RepairSamplingFailure
import GeneralizedSorting.OptionFailure

namespace GeneralizedSorting

/-- Finite enumeration is used only for probability analysis. Execution never
enumerates this state space. -/
noncomputable instance {N : ℕ} : Fintype (RepairState N) :=
  Fintype.ofEquiv (Finset (Fin N) × (Fin N → Finset (Fin N)) ×
    Finset (Fin N × Fin N) × (Fin N → RepairCertificate N))
    ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩,
      fun s => (s.processed, s.remaining, s.known, s.certificates), by intro x; rfl, by intro s; rfl⟩

theorem repairLoop_failure {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (trials fuel : ℕ) (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (hf : repairPotential s < fuel) :
    (((repairLoop P trials fuel s).law (fun q => q.answer h)) none).toReal ≤
      (fuel : ℝ) * (1 / 2 : ℝ) ^ trials := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    unfold repairLoop
    split
    next ha => simp [QueryProgram.law]; positivity
    next ha =>
      rw [QueryProgram.law_bind]
      have hc := optionBind_failure ((repairStep P trials s).law (fun q => q.answer h))
        (fun next => (repairLoop P trials fuel next).law (fun q => q.answer h))
        ((fuel : ℝ) * (1 / 2 : ℝ) ^ trials) (by positivity) (by
          intro next hn
          have hi := repairStep_support P h trials s hs next hn
          have hp := repairStep_progress P h trials s hs hcover next hn
          exact ih next hi (by omega))
      have hb := repairStep_failure P h trials s hs hcover ha
      have hbound := hc.trans (show
          (((repairStep P trials s).law (fun q => q.answer h)) none).toReal +
            (fuel : ℝ) * (1 / 2 : ℝ) ^ trials ≤ ((fuel + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ trials by
        push_cast
        nlinarith)
      convert hbound using 1
      congr 3
      funext a
      cases a <;> rfl

def repairFuel (N : ℕ) : ℕ := (N + 1) ^ 3

theorem repairLoop_public_fuel_failure {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) :
    (((repairLoop P trials (repairFuel N) (repairInitial P)).law (fun q => q.answer h)) none).toReal ≤
      ((N + 1 : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ trials := by
  have hb := repairLoop_failure P h trials (repairFuel N) (repairInitial P)
    (repairInitial_invariant P h) hcover (repairPotential_bound _)
  simpa [repairFuel] using hb

end GeneralizedSorting
