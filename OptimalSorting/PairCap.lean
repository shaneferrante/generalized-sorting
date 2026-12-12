import OptimalSorting.PairedMean

namespace OptimalSorting.Incidences.Array
open Finset SampleCount Model Independent
variable {n : ℕ} {G : Graph n} (a : Array G)

theorem pass_cap_mean (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (hP : P.Nonempty) (rev : Bool) (t s k N : ℕ) (hw : 0 < a.width)
    (hst : s ≤ t) (hn : a.edges.length ≤ n*a.width) (C : Finset ℕ) (hC : a.columns R rev ⊆ C)
    (d : Tape k (Fin a.width)) :
    let K := (2*n) ⌈/⌉ (t+1)
    average (fun v : PassDraw C P a.width k N =>
      if (a.passReport h bits i R P hr rev (2*t) s K d v).value.isNone then (1:ℝ) else 0) ≤
        C.card * Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80) := by
  letI : Nonempty P := hP.to_subtype
  let K := (2*n) ⌈/⌉ (t+1)
  let f := fun (m : C → Tape k (Fin a.width)) (w : Tape N P) =>
    if (a.passReport h bits i R P hr rev (2*t) s K d (m,w)).value.isNone then (1:ℝ) else 0
  dsimp only
  rw [Coarse.average_pair]
  change average (fun m => average (f m)) ≤ _
  rw [Coarse.average_comm f]
  exact (average_mono _ (fun _ => _) (fun w => (a.masked_failure h bits i R P hr rev t s k hw hst hn C hC d w).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hC) (Real.exp_pos _).le))).trans_eq (average_const _)

/-- Failure of either actual traversal pair, with a fresh transposed mask tape
conditional on the first successful report. -/
theorem pair_cap_mean (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (hP : P.Nonempty) (t s k N : ℕ) (hw : 0 < a.width) (hst : s ≤ t)
    (hn : a.edges.length ≤ n*a.width) (C B : Finset ℕ) (hC : a.columns R false ⊆ C)
    (hB : a.columns R true ⊆ B) (d : Tape k (Fin a.width)) :
    let K := (2*n) ⌈/⌉ (t+1)
    average (fun v : PairDraw C B P a.width k N =>
      if (run h bits (a.sampledPair R P hr (2*t) s K d v) i).value.isNone then (1:ℝ) else 0) ≤
        (C.card+B.card:ℝ) * Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80) := by
  letI : Nonempty P := hP.to_subtype
  letI : Nonempty (Fin a.width) := Fin.pos_iff_nonempty.mp hw
  let K := (2*n) ⌈/⌉ (t+1)
  let e := Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80)
  let r := a.passReport h bits i R P hr false (2*t) s K d (C := C) (N := N)
  let fail := fun v => if (r v).value.isNone then (1:ℝ) else 0
  let f := fun (v : PassDraw C P a.width k N) (w : PassDraw B P a.width k N) =>
    if (run h bits (a.sampledPair R P hr (2*t) s K d (v,w)) i).value.isNone then (1:ℝ) else 0
  have he : 0 ≤ B.card*e := mul_nonneg (by positivity) (Real.exp_pos _).le
  have hp (v) : average (f v) ≤ fail v + B.card*e := by
    cases hv : (r v).value with
    | none =>
      have hx (w) : f v w = 1 := by
        unfold f; rw [a.sampledPair_value]; change (if (match (r v).value with | none => (none : Option (Finset ℕ)) | some _ => _).isNone then (1:ℝ) else 0) = _
        rw [hv]; rfl
      rw [show f v = fun _ => 1 from funext hx,average_const]; simp [fail,hv,he]
    | some x =>
      let U := a.remainder R false (2*t) x
      have hu := a.remainder_subset R false (2*t) x
      let r' := a.passReport h bits (i+(r v).bits) U P (hu.trans hr) true (2*t) s K d (C := B) (N := N)
      have hx (w) : f v w = if (r' w).value.isNone then (1:ℝ) else 0 := by
        unfold f; rw [a.sampledPair_value]; change (if (match (r v).value with | none => (none : Option (Finset ℕ)) | some _ => _).isNone then (1:ℝ) else 0) = _
        rw [hv]; change (if ((r' w).value.map _).isNone then (1:ℝ) else 0) = _
        cases (r' w).value <;> rfl
      rw [show f v = _ from funext hx]; simp only [fail,hv,Option.isNone_some,Bool.false_eq_true,if_false,zero_add]
      exact a.pass_cap_mean h bits _ U P (hu.trans hr) hP true t s k N hw hst hn B ((image_subset_image hu).trans hB) d
  have hfirst := a.pass_cap_mean h bits i R P hr hP false t s k N hw hst hn C hC d
  have hh := average_mono _ _ hp
  rw [average_add,average_const] at hh
  dsimp only
  rw [Coarse.average_pair]
  exact hh.trans ((add_le_add_right hfirst _).trans_eq (add_mul ..).symm)

end OptimalSorting.Incidences.Array
