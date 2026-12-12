import OptimalSorting.ScreenedPair

namespace OptimalSorting.Incidences.Array
open Finset SampleCount Model Independent
variable {n : ℕ} {G : Graph n} (a : Array G)

/-- Equation (3) for the complete ordinary pair, including the probability of
a crowded row and both families of inaccurate positive masks. -/
theorem ordinary_pair_loss (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (hp : R ⊆ P) (hP : P.Nonempty) (t K k N l : ℕ)
    (hK : 0 < K) (hN : 0 < N) (hw : 0 < a.width) (d : Tape k (Fin a.width)) (b : Tape l (Fin a.width)) :
    let q := 2*t
    let C := a.columns R false
    let B := a.columns R true
    let W := a.allBad h R hr false q
    let screen := fun z : C → Tape l (Fin a.width) => a.ordinaryScreen R hr q t (extend C z b)
    let e := Real.exp (-(k:ℝ)*(t/(a.width:ℝ))/80)
    let ε := Real.exp (-(l:ℝ)*(t/(96*a.width:ℝ))/80)
    average (fun v : (C → Tape l (Fin a.width)) × PairDraw C B P a.width k N =>
      loss W (run h bits (a.screenedPair screen R P hr q t K d v) i).value) ≤
        (7/3:ℝ)*lossBound P N K W.card +
          W.card*(B.card*Real.exp (a.width*ε - Real.log 2*(t/8:ℝ)) + (C.card+B.card:ℝ)*e) := by
  let C := a.columns R false
  let B := a.columns R true
  let q := 2*t
  let screen := fun z : C → Tape l (Fin a.width) => a.ordinaryScreen R hr q t (extend C z b)
  letI : Nonempty (Tape l (Fin a.width)) := ⟨b⟩
  apply a.screened_loss_mean h bits i R P hr hp hP q t K hK hN hw C B (Subset.refl _) (Subset.refl _) d screen
  · intro z; rw [(a.ordinaryScreen_run h bits i R hr q t (extend C z b)).1]; exact filter_subset ..
  · dsimp only [screen,screenFault]
    simp_rw [(a.ordinaryScreen_run h bits i R hr q t _).1]
    exact a.ordinary_overlap h R hr q t l hw b

/-- Equation (3) for the complete sparse-mistake pair. The last term counts all
three exceptional events on the original, fixed tape product. -/
theorem seeded_pair_loss (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (hp : R ⊆ P) (hP : P.Nonempty) (t s K k N l : ℕ)
    (hK : 0 < K) (hN : 0 < N) (hw : 0 < a.width) (hl : l ≤ a.width)
    (d : Tape k (Fin a.width)) (b : SeedTape a.width l) :
    let q := 2*t
    let C := a.columns R false
    let B := a.columns R true
    let W := a.allBad h R hr false q
    let screen := fun z : C → SeedTape a.width l => a.seedScreen R hr q (extend C z b)
    let e := Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80)
    average (fun v : (C → SeedTape a.width l) × PairDraw C B P a.width k N =>
      loss W (run h bits (a.screenedPair screen R P hr q s K d v) i).value) ≤
        (7/3:ℝ)*lossBound P N K W.card +
          W.card*(B.card*Real.exp (-(l:ℝ)*s^2/(32*(a.width:ℝ)^2)) + (C.card+B.card:ℝ)*e) := by
  let C := a.columns R false
  let B := a.columns R true
  let q := 2*t
  let screen := fun z : C → SeedTape a.width l => a.seedScreen R hr q (extend C z b)
  letI : Nonempty (SeedTape a.width l) := ⟨b⟩
  apply a.screened_loss_mean h bits i R P hr hp hP q s K hK hN hw C B (Subset.refl _) (Subset.refl _) d screen
  · intro z; rw [(a.seedScreen_run h bits i R hr q (extend C z b)).1]; exact filter_subset ..
  · exact a.seeded_overlap h bits i R hr q s l hw hl b

end OptimalSorting.Incidences.Array
