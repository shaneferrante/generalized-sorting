import GeneralizedSorting.TranspositionDistance
import GeneralizedSorting.ExtensionChain
import GeneralizedSorting.CouplingContraction

/-! Concrete couplings driven by a permutation of the finite random labels.
Changing the fair coin according to the selected boundary preserves its law.
-/

namespace GeneralizedSorting

def flipExtensionChoice {N : ℕ} (flip : Fin (N - 1) → Bool)
    (c : ExtensionChoice N) : ExtensionChoice N :=
  (c.1, if flip c.1.1 then !c.2 else c.2)

theorem flipExtensionChoice_involutive {N : ℕ} (flip : Fin (N - 1) → Bool) :
    Function.Involutive (flipExtensionChoice flip) := by
  rintro ⟨k, b⟩
  cases hf : flip k.1 <;> cases b <;> simp [flipExtensionChoice, hf]

def extensionCoinPerm {N : ℕ} (flip : Fin (N - 1) → Bool) : Equiv.Perm (ExtensionChoice N) :=
  (flipExtensionChoice_involutive flip).toPerm (flipExtensionChoice flip)

def transpositionCoinPerm {N : ℕ} (lo hi : Fin N) : Equiv.Perm (ExtensionChoice N) :=
  extensionCoinPerm (fun k => decide (hi.val = lo.val + 1 ∧ k.val = lo.val))

noncomputable def labelCoupling {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (x y : Extension Q)
    (e : Equiv.Perm (ExtensionChoice N)) : PMF (Extension Q × Extension Q) :=
  (PMF.uniformOfFintype (ExtensionChoice N)).map
    (fun c => (extensionStep Q c x, extensionStep Q (e c) y))

theorem labelCoupling_left {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (x y : Extension Q) (e : Equiv.Perm (ExtensionChoice N)) :
    (labelCoupling Q x y e).map Prod.fst = extensionKernel Q x := by
  rw [labelCoupling, PMF.map_comp]
  rfl

theorem labelCoupling_right {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (x y : Extension Q) (e : Equiv.Perm (ExtensionChoice N)) :
    (labelCoupling Q x y e).map Prod.snd = extensionKernel Q y := by
  rw [labelCoupling, PMF.map_comp]
  change (PMF.uniformOfFintype (ExtensionChoice N)).map
    ((fun c => extensionStep Q c y) ∘ e) = _
  rw [← PMF.map_comp, uniform_map_perm]
  rfl

theorem finiteExpect_uniform_perm {α : Type*} [Fintype α] [Nonempty α]
    (e : Equiv.Perm α) (f : α → ℝ) :
    finiteExpect (PMF.uniformOfFintype α) (fun a => f (e a)) =
      finiteExpect (PMF.uniformOfFintype α) f := by
  rw [← finiteExpect_map, uniform_map_perm]

noncomputable def coupledDistance {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (x y : Extension Q)
    (e : Equiv.Perm (ExtensionChoice N)) : ℝ :=
  finiteExpect (PMF.uniformOfFintype (ExtensionChoice N))
    (fun c => (transpositionDistance Q (extensionStep Q c x) (extensionStep Q (e c) y) : ℝ))

theorem labelCoupling_distance {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (x y : Extension Q) (e : Equiv.Perm (ExtensionChoice N)) :
    finiteExpect (labelCoupling Q x y e) (fun xy => (transpositionDistance Q xy.1 xy.2 : ℝ)) =
      coupledDistance Q x y e := by
  rw [labelCoupling, finiteExpect_map]
  rfl

theorem coupledDistance_triangle {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (x y z : Extension Q)
    (e f : Equiv.Perm (ExtensionChoice N)) :
    coupledDistance Q x z (e.trans f) ≤ coupledDistance Q x y e + coupledDistance Q y z f := by
  unfold coupledDistance
  have h := finiteExpect_mono (PMF.uniformOfFintype (ExtensionChoice N)) (fun c =>
    (show (transpositionDistance Q (extensionStep Q c x) (extensionStep Q (f (e c)) z) : ℝ) ≤
      (transpositionDistance Q (extensionStep Q c x) (extensionStep Q (e c) y) : ℝ) +
      (transpositionDistance Q (extensionStep Q (e c) y) (extensionStep Q (f (e c)) z) : ℝ) from
        by exact_mod_cast transpositionDistance_triangle Q _ _ _))
  rw [finiteExpect_add] at h
  have he := finiteExpect_uniform_perm e
    (fun c => (transpositionDistance Q (extensionStep Q c y) (extensionStep Q (f c) z) : ℝ))
  rw [he] at h
  exact h

theorem coupledDistance_self {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (x : Extension Q) :
    coupledDistance Q x x (Equiv.refl _) = 0 := by
  simp [coupledDistance, finiteExpect_const]

/-- Local label couplings compose along valid paths. The local bound remains
an explicit premise until all transposition cases have been checked. -/
theorem path_label_coupling {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (ExtensionChoice N)] (ρ : ℝ)
    (hlocal : ∀ (x y : Extension Q) (lo hi : Fin N), lo < hi →
      y.val = x.val.trans (Equiv.swap lo hi) →
      coupledDistance Q x y (transpositionCoinPerm lo hi) ≤ ρ * (hi.val - lo.val : ℕ))
    {x y : Extension Q} {c : ℕ} (p : TranspositionPath Q x y c) :
    ∃ e : Equiv.Perm (ExtensionChoice N), coupledDistance Q x y e ≤ ρ * c := by
  induction p with
  | refl x => exact ⟨Equiv.refl _, by simp [coupledDistance_self]⟩
  | @cons x y z c lo hi hlt hxy tail ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(transpositionCoinPerm lo hi).trans e, ?_⟩
    have htri := coupledDistance_triangle Q x y z (transpositionCoinPerm lo hi) e
    have hl := hlocal x y lo hi hlt hxy
    push_cast
    nlinarith

end GeneralizedSorting
