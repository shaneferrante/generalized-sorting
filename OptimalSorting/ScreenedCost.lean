import OptimalSorting.PairCost
import OptimalSorting.ScreenedRisk

namespace OptimalSorting.Incidences.Array
open Finset SampleCount Model Independent
variable {n : ℕ} {G : Graph n} (a : Array G)

def weightBudget (sp : Bool) (M s D : ℕ) := if sp then M*s*D else M*D^2

/-- Query cost of a complete ordinary or sparse pair. The degree-product term
for a sparse screen is paid at full size only on its exceptional overlap event.
All cap failures and on-demand mask probes are included in the average. -/
theorem screened_query_mean {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ) (hr : R ⊆ a.allSlots)
    (hp : R ⊆ P) (hP : P.Nonempty) (q s K : ℕ) {k N : ℕ} (hN : 0 < N)
    (hw : 0 < a.width) (hn : a.edges.length ≤ n*a.width)
    (C B : Finset ℕ) (hC : a.columns R false ⊆ C) (hB : a.columns R true ⊆ B)
    (d : Tape k (Fin a.width)) (sp : Bool) (screen : Ω → Program G (Finset ℕ))
    (hsub : ∀ z, (run h bits (screen z) i).value ⊆ R) (V ε : ℝ)
    (hV : average (fun z => ((run h bits (screen z) i).queries:ℝ)) ≤ V)
    (hs : average (fun z => if sp = true ∧ a.screenFault R (a.allBad h R hr false q)
      (run h bits (screen z) i).value s then (1:ℝ) else 0) ≤ ε) :
    let W := a.allBad h R hr false q
    let T := weightBudget sp W.card s a.width
    average (fun t : Ω × PairDraw C B P a.width k N =>
      ((run h bits (a.screenedPair screen R P hr q s K d t) i).queries:ℝ)) ≤
      V + 2*(sampleCost P N k W.card T + traversalCost sp P N k n a.width s K W.card (2*n)) +
        2*((N:ℝ)^2/(P.card:ℝ)^2)*(W.card*a.width^2:ℕ)*ε := by
  letI : Nonempty P := hP.to_subtype
  letI : Nonempty (Fin a.width) := Fin.pos_iff_nonempty.mp hw
  let W := a.allBad h R hr false q
  let T := weightBudget sp W.card s a.width
  let base := 2*(sampleCost P N k W.card T + traversalCost sp P N k n a.width s K W.card (2*n))
  let c := 2*((N:ℝ)^2/(P.card:ℝ)^2)*(W.card*a.width^2:ℕ)
  let f := fun z => if sp = true ∧ a.screenFault R W (run h bits (screen z) i).value s then (1:ℝ) else 0
  let g := fun (z : Ω) (w : PairDraw C B P a.width k N) =>
    ((run h bits (a.screenedPair screen R P hr q s K d (z,w)) i).queries:ℝ)
  have hlocal (z : Ω) : average (g z) ≤ (run h bits (screen z) i).queries + base + c*f z := by
    let r := run h bits (screen z) i
    let U := r.value ∩ R
    have hu : U ⊆ R := inter_subset_right
    have heq : U = r.value := inter_eq_left.mpr (hsub z)
    let W' := a.allBad h U (hu.trans hr) false q
    have hW : W' = U ∩ W := a.allBad_restrict h R U hr hu false false q
    have hWsub : W' ⊆ W := hW ▸ inter_subset_right
    have hWU : W' ⊆ U := hW ▸ inter_subset_left
    let weight := a.crossWeight U W' false
    let price := 2*(sampleCost P N k W.card weight + traversalCost sp P N k n a.width s K W.card (2*n))
    have hplain : weight ≤ W.card*a.width^2 := (a.crossWeight_plain (hu.trans hr) hWU false hw).trans
      (Nat.mul_le_mul_right _ (card_le_card hWsub))
    have hJ : (a.columns U false).card ≤ 2*n ∧ (a.columns U true).card ≤ 2*n :=
      ⟨a.copies U (hu.trans hr) true hw hn,a.copies U (hu.trans hr) false hw hn⟩
    let X := fun w : PairDraw C B P a.width k N =>
      ((run h bits (a.sampledPair U P (hu.trans hr) q s K d w) (i+r.bits)).queries:ℝ)
    have hh : average X ≤ price := a.pair_queries_mean h bits (i+r.bits) U P (hu.trans hr) (hu.trans hp) hP
      q s K hN hw hn C B ((image_subset_image hu).trans hC) ((image_subset_image hu).trans hB) d sp W.card weight
      (2*n) (card_le_card hWsub) le_rfl hJ
    have he (w) : g z w = (r.queries:ℝ)+X w := by
      simp only [g,screenedPair,run_bind]; exact Nat.cast_add (R := ℝ) _ _ 
    rw [show g z = _ from funext he,average_add,average_const]
    apply (add_le_add_left hh _).trans
    change (r.queries:ℝ)+price ≤ r.queries+base+c*f z
    have hbound : (weight:ℝ) ≤ T+(W.card*a.width^2:ℕ)*f z := by
      by_cases hf : sp = true ∧ a.screenFault R W r.value s
      · have h1 : f z = 1 := if_pos hf
        rw [h1,mul_one]
        exact (show (weight:ℝ) ≤ (W.card*a.width^2:ℕ) by exact_mod_cast hplain).trans (le_add_of_nonneg_left (by positivity))
      · have h0 : f z = 0 := if_neg hf
        rw [h0,mul_zero,add_zero]
        cases hsp : sp with
        | false => exact_mod_cast (show weight ≤ T by simpa [T,weightBudget,hsp] using hplain)
        | true =>
          have hn' : ¬a.overlapFault U W' s := fun hbad => hf ⟨hsp,heq ▸ a.overlap_implies_screenFault hu hWsub s hbad⟩
          have h' := a.crossWeight_sparse (hu.trans hr) hWU s hw hn'
          have h'' := Nat.mul_le_mul_right a.width (Nat.mul_le_mul_right s (card_le_card hWsub))
          have hgood : weight ≤ W.card*s*a.width := by
            change 8*weight ≤ _ at h'
            rw [show 5*W'.card*s*a.width = 5*(W'.card*s*a.width) by ring] at h'
            omega
          exact_mod_cast (show weight ≤ T by simpa [T,weightBudget,hsp] using hgood)
    have ht := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (N:ℝ)^2/(P.card:ℝ)^2)
    dsimp only [price,base,sampleCost,c]
    linarith only [ht]
  have hh := average_mono _ _ hlocal
  rw [average_add,average_add,average_const,average_mul] at hh
  dsimp only
  rw [Coarse.average_pair]
  exact hh.trans (add_le_add (add_le_add_right hV _) (mul_le_mul_of_nonneg_left hs (by dsimp [c]; positivity)))

end OptimalSorting.Incidences.Array
