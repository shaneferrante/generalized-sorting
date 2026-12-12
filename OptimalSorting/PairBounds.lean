import OptimalSorting.ScreenedCost
import OptimalSorting.Deferred

namespace OptimalSorting.Incidences.Array
open Finset Model SampleCount Independent
variable {n : ℕ} {G : Graph n} (a : Array G)

/-- Four simultaneous guarantees for the same legal program and input law. -/
structure PairBounds {Ω : Type} [Fintype Ω] (h : Hidden G) (bits : ℕ → Bool) (i : ℕ)
    (prog : Ω → Program G (Option (Finset ℕ))) (R W : Finset ℕ) (queries held mistakes failure : ℝ) : Prop where
  query_mean : average (fun z => ((run h bits (prog z) i).queries:ℝ)) ≤ queries
  held_mean : average (fun z => ((deferred R (run h bits (prog z) i).value).card:ℝ)) ≤ held
  mistake_mean : average (fun z => loss W (run h bits (prog z) i).value) ≤ mistakes
  cap_probability : average (fun z => if (run h bits (prog z) i).value.isNone then (1:ℝ) else 0) ≤ failure

/-- The screen, both fresh mask families and both witness samples share one
product law. The cap pays the whole input in the held bound and zero committed
errors in the mistake bound. -/
theorem complete_pair {Ω : Type} [Fintype Ω] [Nonempty Ω] (h : Hidden G) (bits : ℕ → Bool) (i : ℕ)
    (R P : Finset ℕ) (hr : R ⊆ a.allSlots) (hp : R ⊆ P) (hP : P.Nonempty)
    (t s k N : ℕ) (hN : 0 < N) (hw : 0 < a.width) (hn : a.edges.length ≤ n*a.width) (hst : s ≤ t)
    (hK : 0 < (2*n) ⌈/⌉ (t+1)) (d : Tape k (Fin a.width)) (sp : Bool)
    (screen : Ω → Program G (Finset ℕ)) (hsub : ∀ z, (run h bits (screen z) i).value ⊆ R)
    (Q V ε : ℝ) (hQ : average (fun z => ((run h bits (screen z) i).queries:ℝ)) ≤ Q)
    (hV : average (fun z => ((R \ (run h bits (screen z) i).value).card:ℝ)) ≤ V)
    (hs : average (fun z => if a.screenFault R (a.allBad h R hr false (2*t)) (run h bits (screen z) i).value s
      then (1:ℝ) else 0) ≤ ε) :
    let C := a.columns R false
    let B := a.columns R true
    let W := a.allBad h R hr false (2*t)
    let K := (2*n) ⌈/⌉ (t+1)
    let T := weightBudget sp W.card s a.width
    let δ := (C.card+B.card:ℝ)*Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80)
    PairBounds h bits i (a.screenedPair (C := C) (B := B) (N := N) screen R P hr (2*t) s K d) R W
      (Q + 2*(sampleCost P N k W.card T + traversalCost sp P N k n a.width s K W.card (2*n)) +
        2*((N:ℝ)^2/(P.card:ℝ)^2)*(W.card*a.width^2:ℕ)*(if sp then ε else 0))
      (V + (2*(K*a.width)+(C.card+B.card)*(2*t):ℕ) + R.card*δ)
      ((7/3:ℝ)*lossBound P N K W.card + W.card*(ε+δ)) δ := by
  let C := a.columns R false
  let B := a.columns R true
  let K := (2*n) ⌈/⌉ (t+1)
  constructor
  · apply a.screened_query_mean h bits i R P hr hp hP (2*t) s K hN hw hn C B (Subset.refl _) (Subset.refl _) d sp
      screen hsub Q _ hQ
    cases sp with
    | false => simp [average_const]
    | true => simpa using hs
  · exact a.screened_volume_mean h bits i R P hr hP t s k N hw hst hn C B (Subset.refl _) (Subset.refl _) d screen hsub V hV
  · exact a.screened_loss_mean h bits i R P hr hp hP (2*t) s K hK hN hw C B (Subset.refl _) (Subset.refl _) d screen hsub ε hs
  · exact a.screened_cap_mean h bits i R P hr hP t s k N hw hst hn C B (Subset.refl _) (Subset.refl _) d screen

/-- Screen-specific inputs to the four guarantees. -/
structure ScreenBounds {Ω : Type} [Fintype Ω] (h : Hidden G) (bits : ℕ → Bool) (i : ℕ)
    (screen : Ω → Program G (Finset ℕ)) (R W : Finset ℕ) (s : ℕ) (queries held failure : ℝ) : Prop where
  subset : ∀ z, (run h bits (screen z) i).value ⊆ R
  query_mean : average (fun z => ((run h bits (screen z) i).queries:ℝ)) ≤ queries
  held_mean : average (fun z => ((R \ (run h bits (screen z) i).value).card:ℝ)) ≤ held
  overlap : average (fun z => if a.screenFault R W (run h bits (screen z) i).value s then (1:ℝ) else 0) ≤ failure

theorem ordinary_screen_bounds (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R : Finset ℕ) (hr : R ⊆ a.allSlots)
    (t l : ℕ) (hw : 0 < a.width) (ht : 0 < t) (b : Tape l (Fin a.width)) :
    let C := a.columns R false
    let B := a.columns R true
    let W := a.allBad h R hr false (2*t)
    let ε := Real.exp (-(l:ℝ)*(t/(96*a.width:ℝ))/80)
    a.ScreenBounds h bits i (fun z : C → Tape l (Fin a.width) => a.ordinaryScreen R hr (2*t) t (extend C z b))
      R W t (l*C.card) (256*a.width*W.card/(t:ℝ) + R.card*ε)
      (B.card*Real.exp (a.width*ε-Real.log 2*(t/8:ℝ))) := by
  let C := a.columns R false
  letI : Nonempty (Tape l (Fin a.width)) := ⟨b⟩
  constructor
  · intro z; rw [(a.ordinaryScreen_run h bits i R hr (2*t) t _).1]; exact filter_subset ..
  · apply (average_mono _ (fun _ => _) ?_).trans_eq (average_const _)
    intro z; dsimp only; exact_mod_cast (a.ordinaryScreen_run h bits i R hr (2*t) t (extend C z b)).2.1
  · exact a.ordinary_deferred h bits i R hr (2*t) t l hw ht b
  · dsimp only [screenFault]
    simp_rw [(a.ordinaryScreen_run h bits i R hr (2*t) t _).1]
    exact a.ordinary_overlap h R hr (2*t) t l hw b

theorem seeded_screen_bounds (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R : Finset ℕ) (hr : R ⊆ a.allSlots)
    (t s l : ℕ) (hw : 0 < a.width) (hl : l ≤ a.width) (b : SeedTape a.width l) :
    let C := a.columns R false
    let B := a.columns R true
    let W := a.allBad h R hr false (2*t)
    a.ScreenBounds h bits i (fun z : C → SeedTape a.width l => a.seedScreen R hr (2*t) (extend C z b))
      R W s C.card ((1+l:ℝ)*W.card) (B.card*Real.exp (-(l:ℝ)*s^2/(32*(a.width:ℝ)^2))) := by
  let C := a.columns R false
  letI : Nonempty (SeedTape a.width l) := ⟨b⟩
  constructor
  · intro z; rw [(a.seedScreen_run h bits i R hr (2*t) _).1]; exact filter_subset ..
  · apply (average_mono _ (fun _ => _) ?_).trans_eq (average_const _)
    intro z; dsimp only; exact_mod_cast (a.seedScreen_run h bits i R hr (2*t) (extend C z b)).2.1
  · exact a.seeded_deferred h bits i R hr (2*t) l hw b
  · exact a.seeded_overlap h bits i R hr (2*t) s l hw hl b

end OptimalSorting.Incidences.Array
