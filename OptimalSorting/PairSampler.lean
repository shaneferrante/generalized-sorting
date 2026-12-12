import OptimalSorting.FiniteProgram
import OptimalSorting.PairBounds

namespace OptimalSorting.FiniteProgram
open Finset SampleCount Model Incidences.Array
variable {n : ℕ} {G : Graph n} {α β : Type}

def fromSet (P : Finset ℕ) (hp : P.Nonempty) : FiniteProgram G P :=
  (slot P.card hp.card_pos).map (P.orderIsoOfFin rfl).toEquiv

theorem uniform_fromSet (P : Finset ℕ) (hp : P.Nonempty) : Uniform (G := G) (fromSet P hp) :=
  uniform_equiv (uniform_slot P.card hp.card_pos) _

def columnsDraw (C : Finset ℕ) (p : FiniteProgram G α) := family (C.orderIsoOfFin rfl).toEquiv p

theorem uniform_columns [Fintype α] [Nonempty α] (C : Finset ℕ) {p : FiniteProgram G α} (hp : Uniform p) :
    Uniform (columnsDraw C p) := uniform_family _ hp

def passTapes (C P : Finset ℕ) (hp : P.Nonempty) (D k N : ℕ) (hd : 0 < D) :
    FiniteProgram G (PassDraw C P D k N) :=
  product (columnsDraw C ((slot D hd).vector k)) ((fromSet P hp).vector N)

theorem uniform_passTapes (C P : Finset ℕ) (hp : P.Nonempty) (D k N : ℕ) (hd : 0 < D) :
    Uniform (G := G) (passTapes C P hp D k N hd) := by
  letI := Fin.pos_iff_nonempty.mp hd
  letI := hp.to_subtype
  exact uniform_product (uniform_columns C (uniform_vector (uniform_slot D hd) k)) (uniform_vector (uniform_fromSet P hp) N)

def pairTapes (C B P : Finset ℕ) (hp : P.Nonempty) (D k N : ℕ) (hd : 0 < D) :
    FiniteProgram G (PairDraw C B P D k N) :=
  product (passTapes C P hp D k N hd) (passTapes B P hp D k N hd)

theorem uniform_pairTapes (C B P : Finset ℕ) (hp : P.Nonempty) (D k N : ℕ) (hd : 0 < D) :
    Uniform (G := G) (pairTapes C B P hp D k N hd) :=
  uniform_product (uniform_passTapes C P hp D k N hd) (uniform_passTapes B P hp D k N hd)

def onDraw (p : FiniteProgram G α) (g : α → Program G β) := p.bind fun x => ofFixed (fun _ => false) (g x) 0

theorem eval_onDraw [Fintype α] {p : FiniteProgram G α} (hp : Uniform p)
    (g : α → Program G β) (h : Hidden G) (c : ℝ) (f : β → ℝ) :
    eval h c f (onDraw p g) = average (fun x =>
      let r := run h (fun _ => false) (g x) 0
      c*r.queries+f r.value) := by rw [onDraw,eval_bind,hp]; simp only [eval_fixed]

end OptimalSorting.FiniteProgram

namespace OptimalSorting.Incidences.Array
open Finset SampleCount Model Independent FiniteProgram
variable {n : ℕ} {G : Graph n} (a : Array G)

def blankTape (D k : ℕ) (hd : 0 < D) : Tape k (Fin D) := fun _ => ⟨0,hd⟩

/-- Fresh uniform finite choices for both passes are generated at the call's
actual input. No column mask or witness function is drawn as a single integer. -/
def uniformPair {Ω : Type} (R P : Finset ℕ) (hr : R ⊆ a.allSlots) (hp : P.Nonempty)
    (q s K k N : ℕ) (hw : 0 < a.width) (sampler : FiniteProgram G Ω) (screen : Ω → Program G (Finset ℕ)) :=
  let C := a.columns R false
  let B := a.columns R true
  onDraw (product sampler (pairTapes C B P hp a.width k N hw))
    (a.screenedPair screen R P hr q s K (blankTape _ k hw))

def ordinaryCall (R P : Finset ℕ) (hr : R ⊆ a.allSlots) (hp : P.Nonempty)
    (t K k N l : ℕ) (hw : 0 < a.width) : FiniteProgram G (Option (Finset ℕ)) :=
  let C := a.columns R false
  a.uniformPair R P hr hp (2*t) t K k N hw (columnsDraw C ((slot a.width hw).vector l))
    (fun z => a.ordinaryScreen R hr (2*t) t (extend C z (blankTape _ l hw)))

def seededCall (R P : Finset ℕ) (hr : R ⊆ a.allSlots) (hp : P.Nonempty)
    (t s K k N l : ℕ) (hw : 0 < a.width) : FiniteProgram G (Option (Finset ℕ)) :=
  let C := a.columns R false
  let d := slot a.width hw
  a.uniformPair R P hr hp (2*t) s K k N hw (columnsDraw C (product d (d.vector l)))
    (fun z => a.seedScreen R hr (2*t) (extend C z (⟨0,hw⟩,blankTape _ l hw)))

structure CallBounds (h : Hidden G) (p : FiniteProgram G (Option (Finset ℕ))) (R W : Finset ℕ)
    (queries held mistakes failure : ℝ) : Prop where
  query_mean : eval h 1 (fun _ => 0) p ≤ queries
  held_mean : eval h 0 (fun v => ((deferred R v).card:ℝ)) p ≤ held
  mistake_mean : eval h 0 (loss W) p ≤ mistakes
  cap_probability : eval h 0 (fun v => if v.isNone then (1:ℝ) else 0) p ≤ failure

theorem uniformPair_bounds {Ω : Type} [Fintype Ω] (h : Hidden G)
    (R P : Finset ℕ) (hr : R ⊆ a.allSlots) (hp : P.Nonempty) (q s K k N : ℕ) (hw : 0 < a.width)
    {sampler : FiniteProgram G Ω} (hs : Uniform sampler) (screen : Ω → Program G (Finset ℕ))
    (W : Finset ℕ) (Q V E δ : ℝ)
    (hb : PairBounds h (fun _ => false) 0 (a.screenedPair (C := a.columns R false) (B := a.columns R true) (N := N)
      screen R P hr q s K (blankTape _ k hw)) R W Q V E δ) :
    CallBounds h (a.uniformPair R P hr hp q s K k N hw sampler screen) R W Q V E δ := by
  have hu := uniform_product hs (uniform_pairTapes (G := G) (a.columns R false) (a.columns R true) P hp a.width k N hw)
  constructor
  · simpa only [uniformPair,eval_onDraw hu,one_mul,add_zero] using hb.query_mean
  · simpa only [uniformPair,eval_onDraw hu,zero_mul,zero_add] using hb.held_mean
  · simpa only [uniformPair,eval_onDraw hu,zero_mul,zero_add] using hb.mistake_mean
  · simpa only [uniformPair,eval_onDraw hu,zero_mul,zero_add] using hb.cap_probability

end OptimalSorting.Incidences.Array
