import OptimalSorting.PairCap
import OptimalSorting.SeedOverlap

namespace OptimalSorting.Incidences.Array
open Finset SampleCount Model Independent
variable {n : ℕ} {G : Graph n} (a : Array G)

/-- Run a legal screen, then both masked searches on its returned live edges. -/
def screenedPair {Ω : Type} (screen : Ω → Program G (Finset ℕ)) (R P : Finset ℕ) (hr : R ⊆ a.allSlots)
    (q s K : ℕ) {k N : ℕ} {C B : Finset ℕ} (d : Tape k (Fin a.width))
    (t : Ω × PairDraw C B P a.width k N) : Program G (Option (Finset ℕ)) :=
  (screen t.1).bind fun U => a.sampledPair (U ∩ R) P (inter_subset_right.trans hr) q s K d t.2

def screenFault (R W U : Finset ℕ) (s : ℕ) := ∃ u ∈ a.columns R true, a.crowded U (a.highColumns R W s) u s

instance (R W U : Finset ℕ) (s : ℕ) : Decidable (a.screenFault R W U s) := by unfold screenFault; infer_instance

theorem overlap_implies_screenFault {U R W W' : Finset ℕ} (hu : U ⊆ R) (hw : W' ⊆ W) (s : ℕ)
    (hf : a.overlapFault U W' s) : a.screenFault R W U s := by
  obtain ⟨u,hum,hh⟩ := hf
  refine ⟨u,image_subset_image hu hum,?_⟩
  have hcard := card_le_card (inter_subset_inter (Subset.refl (a.neighbors U true u)) (a.high_mono hu hw s))
  exact lt_of_lt_of_le hh (Nat.mul_le_mul_left 8 hcard)

theorem screened_loss_mean {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ) (hr : R ⊆ a.allSlots)
    (hp : R ⊆ P) (hP : P.Nonempty) (q s K : ℕ) {k N : ℕ} (hK : 0 < K) (hN : 0 < N)
    (hw : 0 < a.width) (C B : Finset ℕ) (hC : a.columns R false ⊆ C) (hB : a.columns R true ⊆ B)
    (d : Tape k (Fin a.width)) (screen : Ω → Program G (Finset ℕ))
    (hsub : ∀ z, (run h bits (screen z) i).value ⊆ R) (ε : ℝ)
    (hs : average (fun z => if a.screenFault R (a.allBad h R hr false q) (run h bits (screen z) i).value s
      then (1:ℝ) else 0) ≤ ε) :
    let W := a.allBad h R hr false q
    let e := Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80)
    average (fun t : Ω × PairDraw C B P a.width k N =>
      loss W (run h bits (a.screenedPair screen R P hr q s K d t) i).value) ≤
        (7/3:ℝ)*lossBound P N K W.card + W.card*(ε + (C.card+B.card:ℝ)*e) := by
  let W := a.allBad h R hr false q
  let e := Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80)
  let g := fun (z : Ω) (w : PairDraw C B P a.width k N) =>
    loss W (run h bits (a.screenedPair screen R P hr q s K d (z,w)) i).value
  let f := fun z => if a.screenFault R W (run h bits (screen z) i).value s then (1:ℝ) else 0
  have hpoint (z : Ω) : average (g z) ≤ (7/3:ℝ)*lossBound P N K W.card + W.card*(f z+(C.card+B.card:ℝ)*e) := by
    let r := run h bits (screen z) i
    let U := r.value ∩ R
    have hu : U ⊆ R := inter_subset_right
    have heq : U = r.value := inter_eq_left.mpr (hsub z)
    let W' := a.allBad h U (hu.trans hr) false q
    have hW : W' = U ∩ W := a.allBad_restrict h R U hr hu false false q
    have hWsub : W' ⊆ W := hW ▸ inter_subset_right
    have hC' : a.columns U false ⊆ C := (image_subset_image hu).trans hC
    have hB' : a.columns U true ⊆ B := (image_subset_image hu).trans hB
    let out := fun w : PairDraw C B P a.width k N => (run h bits (a.sampledPair U P (hu.trans hr) q s K d w) (i+r.bits)).value
    have hh := a.pair_loss_mean h bits (i+r.bits) U P (hu.trans hr) (hu.trans hp) hP q s K hK hN hw C B hC' hB' d W.card (card_le_card hWsub)
    have hfun (w) : g z w = loss W' (out w) := by
      change loss W (run h bits ((screen z).bind _) i).value = _
      rw [run_bind]; change loss W (out w) = loss W' (out w)
      cases ho : out w with
      | none => rfl
      | some V =>
        have hv : V ⊆ U := a.pair_subset h bits (i+r.bits) U P (hu.trans hr) q s K _ _ _ _ V ho
        have hi : W ∩ V = W' ∩ V := by
          rw [hW]; ext j; have hj : j ∈ V → j ∈ U := fun hh => hv hh
          simp only [mem_inter]; tauto
        simp only [loss,hi]
    rw [show g z = fun w => loss W' (out w) from funext hfun]
    apply hh.trans
    have hf : (if a.overlapFault U W' s then (1:ℝ) else 0) ≤ f z := by
      split
      next hot =>
        have hy := a.overlap_implies_screenFault hu hWsub s hot
        rw [heq] at hy
        simp [f,hy,r] at *
      next => dsimp only [f]; split <;> norm_num
    change _ ≤ 7/3*lossBound P N K W.card + W.card*(f z+(C.card+B.card:ℝ)*e)
    exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right hf _) (by positivity)) _
  have hh := average_mono _ _ hpoint
  rw [average_add,average_const,average_mul,average_add,average_const] at hh
  dsimp only
  rw [Coarse.average_pair]
  exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right hs _) (by positivity)) _)

theorem screened_cap_mean {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ) (hr : R ⊆ a.allSlots)
    (hP : P.Nonempty) (t s k N : ℕ) (hw : 0 < a.width) (hst : s ≤ t)
    (hn : a.edges.length ≤ n*a.width) (C B : Finset ℕ) (hC : a.columns R false ⊆ C) (hB : a.columns R true ⊆ B)
    (d : Tape k (Fin a.width)) (screen : Ω → Program G (Finset ℕ)) :
    let K := (2*n) ⌈/⌉ (t+1)
    average (fun v : Ω × PairDraw C B P a.width k N =>
      if (run h bits (a.screenedPair screen R P hr (2*t) s K d v) i).value.isNone then (1:ℝ) else 0) ≤
      (C.card+B.card:ℝ)*Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80) := by
  dsimp only
  rw [Coarse.average_pair]
  apply (average_mono _ (fun _ => _) ?_).trans_eq (average_const _)
  intro z
  let r := run h bits (screen z) i
  let U := r.value ∩ R
  have hu : U ⊆ R := inter_subset_right
  simp only [screenedPair,run_bind]
  exact a.pair_cap_mean h bits (i+r.bits) U P (hu.trans hr) hP t s k N hw hst hn C B
    ((image_subset_image hu).trans hC) ((image_subset_image hu).trans hB) d

end OptimalSorting.Incidences.Array
