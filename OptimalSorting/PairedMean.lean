import OptimalSorting.PairRisk

namespace OptimalSorting.Incidences.Array
open Finset SampleCount Model Independent SearchProgram Layout
variable {n : ℕ} {G : Graph n} (a : Array G)

abbrev PairDraw (C B P : Finset ℕ) (D k N : ℕ) := PassDraw C P D k N × PassDraw B P D k N

def sampledPair (R P : Finset ℕ) (hr : R ⊆ a.allSlots) (q s K : ℕ) {k N : ℕ} {C B : Finset ℕ}
    (d : Tape k (Fin a.width)) (v : PairDraw C B P a.width k N) :=
  a.pair R P hr q s K (extend C v.1.1 d) (extend B v.2.1 d) v.1.2 v.2.2

theorem sampledPair_value (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (q s K : ℕ) {k N : ℕ} {C B : Finset ℕ} (d : Tape k (Fin a.width))
    (v : PassDraw C P a.width k N) (w : PassDraw B P a.width k N) :
    let r := a.passReport h bits i R P hr false q s K d v
    (run h bits (a.sampledPair R P hr q s K d (v,w)) i).value = match r.value with
      | none => none
      | some x =>
        let U := a.remainder R false q x
        let hU := (a.remainder_subset R false q x).trans hr
        (a.passReport h bits (i+r.bits) U P hU true q s K d w).value.map (a.remainder U true q) := by
  simp only [sampledPair,pair,passReport,run_bind]
  split
  next he => rw [he]; rfl
  next x he =>
    rw [he,run_bind]
    dsimp only
    split <;> rename_i hs <;> simp only [hs,run,Option.map_none,Option.map_some]

theorem pass_fault_mean (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (hP : P.Nonempty) (rev : Bool) (q s k N : ℕ) (hw : 0 < a.width)
    (C : Finset ℕ) (hC : a.columns R rev ⊆ C) (d : Tape k (Fin a.width)) :
    let W := a.allBad h R hr rev q
    average (fun v : PassDraw C P a.width k N =>
      if positiveFault W (a.code (!rev)) s (a.passNeg h R hr rev q s d v.1) then (1:ℝ) else 0) ≤
      C.card * Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80) := by
  letI : Nonempty P := hP.to_subtype
  let f := fun (m : C → Tape k (Fin a.width)) =>
    if positiveFault (a.allBad h R hr rev q) (a.code (!rev)) s (a.passNeg h R hr rev q s d m) then (1:ℝ) else 0
  dsimp only
  rw [Coarse.average_pair]
  change average (fun m => average (fun _ : Tape N P => f m)) ≤ _
  simp_rw [average_const]
  exact (a.positive_failure h bits i R hr rev q s k hw C hC d).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hC) (Real.exp_pos _).le)

/-- Equation (3) on a fixed post-screen input. Both masks and both witness
samples are random; the second experiment starts on the first report's actual
remainder. Failures defer the whole input and commit zero mistakes. -/
theorem pair_loss_mean (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (hp : R ⊆ P) (hP : P.Nonempty) (q s K : ℕ) {k N : ℕ}
    (hK : 0 < K) (hN : 0 < N) (hw : 0 < a.width) (C B : Finset ℕ)
    (hC : a.columns R false ⊆ C) (hB : a.columns R true ⊆ B) (d : Tape k (Fin a.width))
    (M : ℕ) (hm : (a.allBad h R hr false q).card ≤ M) :
    let W := a.allBad h R hr false q
    let e := Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80)
    average (fun v : PairDraw C B P a.width k N =>
      loss W (run h bits (a.sampledPair R P hr q s K d v) i).value) ≤
      (7/3:ℝ)*lossBound P N K M +
        M*((if a.overlapFault R W s then (1:ℝ) else 0) + (C.card+B.card:ℝ)*e) := by
  letI : Nonempty P := hP.to_subtype
  letI : Nonempty (Fin a.width) := Fin.pos_iff_nonempty.mp hw
  let W := a.allBad h R hr false q
  let e := Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80)
  let ov := if a.overlapFault R W s then (1:ℝ) else 0
  let r := a.passReport h bits i R P hr false q s K d (C := C) (N := N)
  let neg := a.passNeg h R hr false q s d (C := C)
  let Z := fun v : PassDraw C P a.width k N => loss (W.filter fun j => neg v.1 (a.code true j))
    ((r v).value.map (a.remainder R false q))
  let f := fun v : PassDraw C P a.width k N => if positiveFault W (a.code true) s (neg v.1) then (1:ℝ) else 0
  let X := fun (v : PassDraw C P a.width k N) (w : PassDraw B P a.width k N) =>
    loss W (run h bits (a.sampledPair R P hr q s K d (v,w)) i).value
  have hpoint (v) : average (X v) ≤ lossBound P N K M + (4/3:ℝ)*Z v + M*((ov+f v)+B.card*e) := by
    cases hv : (r v).value with
    | none =>
      have hzero (w) : X v w = 0 := by
        unfold X
        rw [a.sampledPair_value]
        change loss W (match (r v).value with | none => _ | some x => _) = _
        rw [hv]; rfl
      have hz : Z v = 0 := by simp [Z,hv,loss]
      have ho : 0 ≤ ov := by dsimp only [ov]; split <;> norm_num
      have hf : 0 ≤ f v := by dsimp only [f]; split <;> norm_num
      rw [show X v = fun _ => 0 from funext hzero,average_const,hz,mul_zero,add_zero]
      exact add_nonneg (lossBound_nonneg ..) (by dsimp [e]; positivity)
    | some x =>
      let U := a.remainder R false q x
      have hu := a.remainder_subset R false q x
      let t := i+(r v).bits
      let Y := fun w : PassDraw B P a.width k N =>
        loss W ((a.passReport h bits t U P (hu.trans hr) true q s K d w).value.map (a.remainder U true q))
      have heq (w) : X v w = Y w := by
        unfold X; rw [a.sampledPair_value]
        change loss W (match (r v).value with | none => _ | some x => _) = _
        rw [hv]
      have hB' : a.columns U true ⊆ B := (image_subset_image hu).trans hB
      have hsec := a.second_loss_mean h bits t R U P hr hu hp hP q s K hK hN hw B hB' d M hm (neg v.1)
      have hz : Z v = ((W.filter (fun j => neg v.1 (a.code true j))) ∩ U).card := by simp [Z,hv,U,loss]
      rw [show X v = Y from funext heq,hz]
      exact hsec
  have hz : average Z ≤ lossBound P N K M := a.pass_loss_mean h bits i R P hr hp hP false q s K hK hN C d M hm
  have hf : average f ≤ C.card*e := a.pass_fault_mean h bits i R P hr hP false q s k N hw C hC d
  have hh := average_mono _ _ hpoint
  rw [average_add,average_add,average_const,average_mul,average_mul,average_add,average_add,average_const,average_const] at hh
  dsimp only
  rw [Coarse.average_pair]
  apply hh.trans
  have h₁ := mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 4/3)
  have h₂ := mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ M)
  change _ ≤ 7/3*lossBound P N K M + M*(ov+((C.card:ℝ)+B.card)*e)
  linarith only [h₁,h₂]

end OptimalSorting.Incidences.Array
