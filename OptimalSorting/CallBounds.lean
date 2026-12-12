import OptimalSorting.PairSampler
import OptimalSorting.PairRates

namespace OptimalSorting.Incidences.Array
open Finset SampleCount Model FiniteProgram Independent PairParameters Phases
variable {n : ℕ} {G : Graph n} (a : Array G)

theorem weaken_call {h : Hidden G} {p : FiniteProgram G (Option (Finset ℕ))} {R W : Finset ℕ}
    {Q V E δ Q' V' E' δ' : ℝ} (hb : CallBounds h p R W Q V E δ)
    (hq : Q ≤ Q') (hv : V ≤ V') (he : E ≤ E') (hf : δ ≤ δ') : CallBounds h p R W Q' V' E' δ' :=
  ⟨hb.query_mean.trans hq,hb.held_mean.trans hv,hb.mistake_mean.trans he,hb.cap_probability.trans hf⟩

noncomputable def pairRisk (D s k : ℕ) (C B : Finset ℕ) :=
  (C.card+B.card:ℝ)*Real.exp (-(k:ℝ)*(s/(D:ℝ))/80)

noncomputable def flagError (D t l : ℕ) := Real.exp (-(l:ℝ)*(t/(96*D:ℝ))/80)

noncomputable def flagRisk (D t l : ℕ) (B : Finset ℕ) :=
  (B.card:ℝ)*Real.exp (D*flagError D t l - Real.log 2*(t/8:ℝ))

noncomputable def seedRisk (D s l : ℕ) (B : Finset ℕ) :=
  (B.card:ℝ)*Real.exp (-(l:ℝ)*s^2/(32*(D:ℝ)^2))

theorem ordinary_call_bounds (h : Hidden G) (R P : Finset ℕ) (hr : R ⊆ a.allSlots)
    (hp : R ⊆ P) (hP : P.Nonempty) (t k N l : ℕ) (ht : 0 < t) (hN : 0 < N)
    (hw : 0 < a.width) (hn : a.edges.length ≤ n*a.width) (hK : 0 < (2*n) ⌈/⌉ (t+1)) :
    let C := a.columns R false
    let B := a.columns R true
    let W := a.allBad h R hr false (2*t)
    let K := (2*n) ⌈/⌉ (t+1)
    let D := a.width
    let δ := pairRisk D t k C B
    CallBounds h (a.ordinaryCall R P hr hP t K k N l hw) R W
      (l*C.card + 2*(sampleCost P N k W.card (W.card*D^2) + (2*(K*D):ℕ)))
      (256*D*W.card/(t:ℝ) + R.card*flagError D t l +
        (2*(K*D)+(C.card+B.card)*(2*t):ℕ) + R.card*δ)
      ((7/3:ℝ)*lossBound P N K W.card + W.card*(flagRisk D t l B+δ)) δ := by
  letI := Fin.pos_iff_nonempty.mp hw
  let C := a.columns R false
  let b := blankTape a.width l hw
  have hs := a.ordinary_screen_bounds h (fun _ => false) 0 R hr t l hw ht b
  have hb := a.complete_pair h (fun _ => false) 0 R P hr hp hP t t k N hN hw hn le_rfl hK
    (blankTape a.width k hw) false _ hs.subset _ _ _ hs.query_mean hs.held_mean hs.overlap
  have hu := a.uniformPair_bounds h R P hr hP (2*t) t _ k N hw
    (uniform_columns C (uniform_vector (uniform_slot a.width hw) l)) _ _ _ _ _ _ hb
  simpa only [ordinaryCall,weightBudget,traversalCost,Bool.false_eq_true,if_false,mul_zero,add_zero,pairRisk,flagError,flagRisk] using hu

theorem seeded_call_bounds (h : Hidden G) (R P : Finset ℕ) (hr : R ⊆ a.allSlots)
    (hp : R ⊆ P) (hP : P.Nonempty) (t s k N l : ℕ) (hst : s ≤ t) (hl : l ≤ a.width) (hN : 0 < N)
    (hw : 0 < a.width) (hn : a.edges.length ≤ n*a.width) (hK : 0 < (2*n) ⌈/⌉ (t+1)) :
    let C := a.columns R false
    let B := a.columns R true
    let W := a.allBad h R hr false (2*t)
    let K := (2*n) ⌈/⌉ (t+1)
    let D := a.width
    let δ := pairRisk D s k C B
    let ε := seedRisk D s l B
    CallBounds h (a.seededCall R P hr hP t s K k N l hw) R W
      (C.card + 2*(sampleCost P N k W.card (W.card*s*D) + traversalCost true P N k n D s K W.card (2*n)) +
        2*((N:ℝ)^2/(P.card:ℝ)^2)*(W.card*D^2:ℕ)*ε)
      ((1+l:ℝ)*W.card + (2*(K*D)+(C.card+B.card)*(2*t):ℕ) + R.card*δ)
      ((7/3:ℝ)*lossBound P N K W.card + W.card*(ε+δ)) δ := by
  letI := Fin.pos_iff_nonempty.mp hw
  let C := a.columns R false
  let b : SeedTape a.width l := (⟨0,hw⟩,blankTape a.width l hw)
  have hs := a.seeded_screen_bounds h (fun _ => false) 0 R hr t s l hw hl b
  have hb := a.complete_pair h (fun _ => false) 0 R P hr hp hP t s k N hN hw hn hst hK
    (blankTape a.width k hw) true _ hs.subset _ _ _ hs.query_mean hs.held_mean hs.overlap
  have hu := a.uniformPair_bounds h R P hr hP (2*t) s _ k N hw (uniform_columns C
    (uniform_product (uniform_slot a.width hw) (uniform_vector (uniform_slot a.width hw) l))) _ _ _ _ _ _ hb
  exact hu

end OptimalSorting.Incidences.Array
