import GeneralizedSorting.FiniteProbability

/-! Finite coupling contraction and its event-probability consequence. The
one-step contraction hypothesis must be proved for the extension chain before
this theorem yields a sampler guarantee; it is not an algorithmic axiom.
-/

namespace GeneralizedSorting

noncomputable def kernelWalk {α : Type*} (K : α → PMF α) : ℕ → α → PMF α
  | 0, x => PMF.pure x
  | t + 1, x => (kernelWalk K t x).bind K

theorem kernelWalk_stationary {α : Type*} (K : α → PMF α) (π : PMF α)
    (hπ : π.bind K = π) (t : ℕ) : π.bind (kernelWalk K t) = π := by
  induction t with
  | zero => exact PMF.bind_pure _
  | succ t ih =>
    change π.bind (fun x => (kernelWalk K t x).bind K) = π
    rw [← PMF.bind_bind, ih, hπ]

theorem kernelWalk_map {α β : Type*} (K : α → PMF α) (L : β → PMF β)
    (f : α → β) (hmarg : ∀ x, (K x).map f = L (f x)) (t : ℕ) (x : α) :
    (kernelWalk K t x).map f = kernelWalk L t (f x) := by
  induction t with
  | zero => exact PMF.pure_map _ _
  | succ t ih =>
    change ((kernelWalk K t x).bind K).map f = (kernelWalk L t (f x)).bind L
    rw [PMF.map_bind]
    simp_rw [hmarg]
    change (kernelWalk K t x).bind (L ∘ f) = _
    rw [← PMF.bind_map, ih]

theorem kernelWalk_contraction {α : Type*} [Fintype α] (K : α → PMF α)
    (potential : α → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hstep : ∀ x, finiteExpect (K x) potential ≤ ρ * potential x)
    (t : ℕ) (x : α) :
    finiteExpect (kernelWalk K t x) potential ≤ ρ ^ t * potential x := by
  induction t with
  | zero => simp [kernelWalk, finiteExpect_pure]
  | succ t ih =>
    change finiteExpect ((kernelWalk K t x).bind K) potential ≤ _
    rw [finiteExpect_bind]
    calc
      _ ≤ finiteExpect (kernelWalk K t x) (fun y => ρ * potential y) :=
        finiteExpect_mono _ hstep
      _ = ρ * finiteExpect (kernelWalk K t x) potential := finiteExpect_mul_const _ _ _
      _ ≤ ρ * (ρ ^ t * potential x) := mul_le_mul_of_nonneg_left ih hρ
      _ = _ := by rw [pow_succ]; ring

/-- A genuine joint transition with both prescribed marginals. -/
structure KernelCoupling {α : Type*} (K : α → PMF α) where
  joint : α × α → PMF (α × α)
  left : ∀ xy, (joint xy).map Prod.fst = K xy.1
  right : ∀ xy, (joint xy).map Prod.snd = K xy.2

noncomputable def stationaryCoupledWalk {α : Type*} (K : α → PMF α)
    (C : KernelCoupling K) (π : PMF α) (t : ℕ) (x : α) : PMF (α × α) :=
  π.bind (fun y => kernelWalk C.joint t (x, y))

theorem stationaryCoupledWalk_left {α : Type*} (K : α → PMF α)
    (C : KernelCoupling K) (π : PMF α) (t : ℕ) (x : α) :
    (stationaryCoupledWalk K C π t x).map Prod.fst = kernelWalk K t x := by
  rw [stationaryCoupledWalk, PMF.map_bind]
  simp_rw [kernelWalk_map C.joint K Prod.fst C.left]
  exact PMF.bind_const _ _

theorem stationaryCoupledWalk_right {α : Type*} (K : α → PMF α)
    (C : KernelCoupling K) (π : PMF α) (hπ : π.bind K = π) (t : ℕ) (x : α) :
    (stationaryCoupledWalk K C π t x).map Prod.snd = π := by
  rw [stationaryCoupledWalk, PMF.map_bind]
  simp_rw [kernelWalk_map C.joint K Prod.snd C.right]
  exact kernelWalk_stationary K π hπ t

/-- Quantitative mixing stated as a bound for every event. Applying this to
pair-order events is sufficient for the balanced-prediction sampler. -/
theorem finite_chain_event_bound {α : Type*} [Fintype α] [DecidableEq α]
    (K : α → PMF α) (C : KernelCoupling K) (π : PMF α) (hπ : π.bind K = π)
    (d : α → α → ℝ) (D ρ : ℝ) (hρ : 0 ≤ ρ)
    (hzero : ∀ x y, 0 ≤ d x y) (hsep : ∀ x y, x ≠ y → 1 ≤ d x y)
    (hdiam : ∀ x y, d x y ≤ D)
    (hcontract : ∀ xy, finiteExpect (C.joint xy) (fun uv => d uv.1 uv.2) ≤ ρ * d xy.1 xy.2)
    (t : ℕ) (x : α) (A : Finset α) :
    |eventProbability (kernelWalk K t x) A - eventProbability π A| ≤ ρ ^ t * D := by
  let J := stationaryCoupledWalk K C π t x
  have hgap := coupling_event_gap (kernelWalk K t x) π J
    (stationaryCoupledWalk_left K C π t x)
    (stationaryCoupledWalk_right K C π hπ t x) d hzero hsep A
  apply hgap.trans
  change finiteExpect (π.bind (fun y => kernelWalk C.joint t (x, y)))
    (fun uv => d uv.1 uv.2) ≤ _
  rw [finiteExpect_bind]
  calc
    _ ≤ finiteExpect π (fun y => ρ ^ t * d x y) :=
      finiteExpect_mono _ (fun y => kernelWalk_contraction C.joint _ ρ hρ hcontract t (x, y))
    _ ≤ finiteExpect π (fun _ => ρ ^ t * D) :=
      finiteExpect_mono _ (fun y => mul_le_mul_of_nonneg_left (hdiam x y) (pow_nonneg hρ t))
    _ = _ := finiteExpect_const _ _

end GeneralizedSorting
