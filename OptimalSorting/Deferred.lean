import OptimalSorting.PairVolume

namespace OptimalSorting.Incidences.Array
open Finset SampleCount Model Independent
variable {n : ℕ} {G : Graph n} (a : Array G)

/-- A cap failure defers the entire entry set. -/
def deferred (R : Finset ℕ) : Option (Finset ℕ) → Finset ℕ
  | none => R
  | some V => R \ V

theorem screened_volume_mean {Ω : Type} [Fintype Ω] [Nonempty Ω] (h : Hidden G) (bits : ℕ → Bool)
    (i : ℕ) (R P : Finset ℕ) (hr : R ⊆ a.allSlots) (hP : P.Nonempty) (t s k N : ℕ)
    (hw : 0 < a.width) (hst : s ≤ t) (hn : a.edges.length ≤ n*a.width)
    (C B : Finset ℕ) (hC : a.columns R false ⊆ C) (hB : a.columns R true ⊆ B) (d : Tape k (Fin a.width))
    (screen : Ω → Program G (Finset ℕ)) (hsub : ∀ z, (run h bits (screen z) i).value ⊆ R)
    (V : ℝ) (hV : average (fun z => ((R \ (run h bits (screen z) i).value).card:ℝ)) ≤ V) :
    let K := (2*n) ⌈/⌉ (t+1)
    let e := Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80)
    average (fun z : Ω × PairDraw C B P a.width k N =>
      ((deferred R (run h bits (a.screenedPair screen R P hr (2*t) s K d z) i).value).card:ℝ)) ≤
      V + (2*(K*a.width) + (C.card+B.card)*(2*t):ℕ) + R.card*((C.card+B.card:ℝ)*e) := by
  letI : Nonempty P := hP.to_subtype
  letI : Nonempty (Fin a.width) := Fin.pos_iff_nonempty.mp hw
  let K := (2*n) ⌈/⌉ (t+1)
  let q := 2*t
  let T := 2*(K*a.width)+(C.card+B.card)*q
  let out := fun z : Ω × PairDraw C B P a.width k N => (run h bits (a.screenedPair screen R P hr q s K d z) i).value
  let vol := fun z : Ω => (R \ (run h bits (screen z) i).value).card
  let flt := fun z => if (out z).isNone then (1:ℝ) else 0
  have hlocal (z : Ω × PairDraw C B P a.width k N) :
      ((deferred R (out z)).card:ℝ) ≤ vol z.1 + (T:ℝ) + R.card*flt z := by
    cases ho : out z with
    | none =>
      simp only [deferred,flt,ho,Option.isNone_none,if_true,mul_one]
      exact le_add_of_nonneg_left (by positivity)
    | some X =>
      let r := run h bits (screen z.1) i
      let U := r.value ∩ R
      have hu : U ⊆ R := inter_subset_right
      have hz : U = r.value := inter_eq_left.mpr (hsub z.1)
      change (run h bits ((screen z.1).bind _) i).value = some X at ho
      rw [run_bind] at ho
      change (run h bits (a.sampledPair U P (hu.trans hr) q s K d z.2) (i+r.bits)).value = some X at ho
      have hx := a.pair_volume h bits (i+r.bits) U P (hu.trans hr) q s K hw d z.2 ho
      have hX : X ⊆ U := a.pair_subset h bits (i+r.bits) U P (hu.trans hr) q s K _ _ _ _ X ho
      have hc : (a.columns U false).card ≤ C.card := card_le_card ((image_subset_image hu).trans hC)
      have hb : (a.columns U true).card ≤ B.card := card_le_card ((image_subset_image hu).trans hB)
      have hsize : (U \ X).card ≤ T := hx.trans (Nat.add_le_add_left (Nat.mul_le_mul_right q (Nat.add_le_add hc hb)) _)
      have hsum : (R \ X).card = vol z.1+(U \ X).card := by
        change _ = (R \ r.value).card+_
        rw [← hz,card_sdiff_of_subset hu,card_sdiff_of_subset hX,card_sdiff_of_subset (hX.trans hu)]
        have := card_le_card hX; have := card_le_card hu; omega
      have ho' : out z = some X := by simpa only [out,screenedPair,run_bind] using ho
      simp only [deferred,flt,ho',Option.isNone_some,Bool.false_eq_true,if_false,mul_zero,add_zero]
      exact_mod_cast hsum.trans_le (Nat.add_le_add_left hsize _)
  have hf := a.screened_cap_mean h bits i R P hr hP t s k N hw hst hn C B hC hB d screen
  have hmean : average (fun z : Ω × PairDraw C B P a.width k N => (vol z.1:ℝ)) ≤ V := by
    rw [Coarse.average_pair]
    change average (fun x => average (fun _ : PairDraw C B P a.width k N => (vol x:ℝ))) ≤ _
    simpa only [average_const] using hV
  have hh := average_mono _ _ hlocal
  rw [average_add,average_add,average_const,average_mul] at hh
  exact hh.trans (add_le_add (add_le_add_right hmean _) (mul_le_mul_of_nonneg_left hf (by positivity)))

end OptimalSorting.Incidences.Array
