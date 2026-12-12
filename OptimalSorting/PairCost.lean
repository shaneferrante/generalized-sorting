import OptimalSorting.PassCost

namespace OptimalSorting.Incidences.Array
open Finset Model SampleCount Independent
variable {n : ℕ} {G : Graph n} (a : Array G)

theorem sampledPair_queries (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (q s K : ℕ) {k N : ℕ} {C B : Finset ℕ} (d : Tape k (Fin a.width))
    (v : PassDraw C P a.width k N) (w : PassDraw B P a.width k N) :
    let r := a.passReport h bits i R P hr false q s K d v
    (run h bits (a.sampledPair R P hr q s K d (v,w)) i).queries =
      r.queries + match r.value with
      | none => 0
      | some x =>
        let U := a.remainder R false q x
        let hU := (a.remainder_subset R false q x).trans hr
        (a.passReport h bits (i+r.bits) U P hU true q s K d w).queries := by
  simp only [sampledPair,pair,passReport,run_bind]
  congr 1
  split
  next he => simp [he,run]
  next x he =>
    simp only [he,run_bind]
    split <;> simp [run]

/-- Query cost at entry to the post-screen pair. Both costs include paths
aborted by a selection cap. A common bound on the physical cross weight remains
valid on the transposed, adaptively chosen subgraph. -/
theorem pair_queries_mean (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (hp : R ⊆ P) (hP : P.Nonempty) (q s K : ℕ) {k N : ℕ} (hN : 0 < N)
    (hw : 0 < a.width) (hn : a.edges.length ≤ n*a.width) (C B : Finset ℕ)
    (hC : a.columns R false ⊆ C) (hB : a.columns R true ⊆ B) (d : Tape k (Fin a.width))
    (sp : Bool) (M T J : ℕ) (hm : (a.allBad h R hr false q).card ≤ M)
    (ht : a.crossWeight R (a.allBad h R hr false q) false ≤ T)
    (hj : (a.columns R false).card ≤ J ∧ (a.columns R true).card ≤ J) :
    average (fun v : PairDraw C B P a.width k N =>
      ((run h bits (a.sampledPair R P hr q s K d v) i).queries:ℝ)) ≤
        2*(sampleCost P N k M T + traversalCost sp P N k n a.width s K M J) := by
  letI : Nonempty P := hP.to_subtype
  letI : Nonempty (Fin a.width) := Fin.pos_iff_nonempty.mp hw
  let W := a.allBad h R hr false q
  let r := a.passReport h bits i R P hr false q s K d (C := C) (N := N)
  let X := fun (v : PassDraw C P a.width k N) (w : PassDraw B P a.width k N) =>
    ((run h bits (a.sampledPair R P hr q s K d (v,w)) i).queries:ℝ)
  let price := sampleCost P N k M T + traversalCost sp P N k n a.width s K M J
  have hp' : 0 ≤ price := add_nonneg (sampleCost_nonneg ..) (traversalCost_nonneg ..)
  have hcond (v) : average (X v) ≤ (r v).queries + price := by
    cases hr₁ : (r v).value with
    | none =>
      have he (w) : X v w = (r v).queries := by
        unfold X; rw [a.sampledPair_queries]
        change (((r v).queries + match (r v).value with | none => 0 | some _ => _ : ℕ):ℝ) = _
        simp [hr₁]
      rw [show X v = _ from funext he,average_const]
      exact le_add_of_nonneg_right hp'
    | some x =>
      let U := a.remainder R false q x
      have hu := a.remainder_subset R false q x
      let W' := a.allBad h U (hu.trans hr) true q
      let r' := a.passReport h bits (i+(r v).bits) U P (hu.trans hr) true q s K d (C := B) (N := N)
      have he (w) : X v w = (r v).queries + ((r' w).queries:ℝ) := by
        unfold X; rw [a.sampledPair_queries]
        change (((r v).queries + match (r v).value with | none => 0 | some _ => _ : ℕ):ℝ) = _
        simp [hr₁,r',r,U]
      have hwEq : W' = U ∩ W := a.allBad_restrict h R U hr hu false true q
      have hW' : W' ⊆ W := hwEq ▸ inter_subset_right
      have hT : a.crossWeight U W' true ≤ T := (a.crossWeight_mono hu hW' true).trans
        ((a.crossWeight_transpose R W false).le.trans ht)
      have hh := a.pass_queries_mean h bits (i+(r v).bits) U P (hu.trans hr) (hu.trans hp) hP true q s K
        hN hw hn B ((image_subset_image hu).trans hB) d sp M T J ((card_le_card hW').trans hm) hT
        ((card_le_card (image_subset_image (f := a.code (!true)) hu)).trans hj.2)
      rw [show X v = _ from funext he,average_add,average_const]
      exact add_le_add_left hh _
  have h₁ := a.pass_queries_mean h bits i R P hr hp hP false q s K hN hw hn C hC d sp M T J hm ht hj.1
  have hh := average_mono _ _ hcond
  rw [average_add,average_const] at hh
  rw [Coarse.average_pair]
  exact hh.trans ((add_le_add_right h₁ _).trans_eq (two_mul price).symm)

end OptimalSorting.Incidences.Array
