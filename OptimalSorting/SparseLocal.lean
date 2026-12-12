import OptimalSorting.SparseRates

namespace OptimalSorting.Incidences.Array
open Finset Model SampleCount FiniteProgram PairParameters Phases Real
variable {n : ℕ} {G : Graph n} (a : Array G)

set_option maxHeartbeats 1200000 in
/-- The local dense-node estimates (11)–(13) for a fresh split. The whole input
has m real edges and the degree width is its ceiling density. -/
theorem seeded_local (h : Hidden G) (q M : ℕ) (hpos : 0 < q) (hqM : q ≤ M)
    (hD : 512*M ≤ a.width) (hDn : a.width ≤ n) (hn2 : 2 ≤ n)
    (hn : a.edges.length ≤ n*a.width) (hden : n*a.width ≤ 2*a.edges.length)
    (hl : seedDraws n M ≤ a.width) :
    let D := a.width
    let hw : 0 < D := by dsimp [D]; omega
    let P := padding n D
    let hP : P.Nonempty := ⟨0,mem_range.mpr (mul_pos (mul_pos (by decide) (by omega : 0 < n)) hw)⟩
    let t := D/(128*q)
    let s := seedQuota D M
    let K := (2*n) ⌈/⌉ (t+1)
    let W := a.allBad h a.allSlots (Subset.refl _) false (2*t)
    let l := seedDraws n M
    CallBounds h (a.seededCall a.allSlots P (Subset.refl _) hP t s K (maskDraws n D s) (2*n) l hw) a.allSlots W
      (20*n+(8+2*sparseMaskConstant:ℝ)*(W.card/(M:ℝ)))
      ((1+l:ℝ)*W.card + 1024*n*q + a.edges.length/(4*q:ℝ)+1)
      (1+180000*(n:ℝ)*q*log (2+W.card/((n:ℝ)*q))) (4*n*rare n) := by
  let D := a.width
  let P := padding n D
  let t := D/(128*q)
  let s := seedQuota D M
  let K := (2*n) ⌈/⌉ (t+1)
  let k := maskDraws n D s
  let l := seedDraws n M
  let R := a.allSlots
  let W := a.allBad h R (Subset.refl _) false (2*t)
  let B := a.columns R true
  let C := a.columns R false
  have hM : 0 < M := hpos.trans_le hqM
  have hw : 0 < D := by dsimp [D]; omega
  have hn' : 0 < n := by omega
  have hP : P.Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
  have hs := sparse_quota hpos hqM hD
  have hL : 0 < L n := (by decide : 0 < 2).trans_le (two_le_L hn2)
  have hcap := star_budget (n := n) (by positivity : 0 < 128*q) hw hDn
  have hK : 0 < K := hcap.2.2
  have hcap' : (K:ℝ)*D ≤ 512*n*q := by
    have hh : D*K ≤ 4*n*(128*q) := hcap.2.1
    rw [mul_comm]; exact_mod_cast hh.trans_eq (show 4*n*(128*q) = 512*n*q by ring)
  have hcapMax : K ≤ 2*n := (ceilDiv_le_iff_le_mul (Nat.succ_pos t)).mpr (by nlinarith [show 0 ≤ t*(2*n) by omega])
  have hmax : (K:ℝ)*D ≤ 2*(n:ℝ)^2 := by
    exact_mod_cast ((Nat.mul_le_mul hcapMax hDn).trans_eq (show 2*n*n = 2*n^2 by ring))
  have hslots : R.card ≤ n^2 := (card_range _).le.trans (hn.trans ((Nat.mul_le_mul_left n hDn).trans_eq (by ring)))
  have hW : W.card ≤ n^2 := (card_le_card (a.eligible_subset h R _ (Subset.refl _) false (2*t) _)).trans hslots
  have hc := a.copies R (Subset.refl _) true hw hn
  have hb := a.copies R (Subset.refl _) false hw hn
  have hc' : (C.card:ℝ) ≤ 2*n := by exact_mod_cast hc
  have hb' : (B.card:ℝ) ≤ 2*n := by exact_mod_cast hb
  have hr : 0 ≤ rare n := by unfold rare; positivity
  have hm := mask_tail n D s hw hs.1
  let e := Real.exp (-(k:ℝ)*(s/(D:ℝ))/80)
  have hδ : pairRisk D s k C B ≤ 4*n*rare n :=
    mul_le_mul (by linarith only [hc',hb']) hm (exp_pos _).le (by positivity)
  have hε : seedRisk D s l B ≤ 2*n*rare n :=
    mul_le_mul hb' (seed_row_tail n D M hM hD) (exp_pos _).le (by positivity)
  have hδ' : pairRisk D s k C B ≤ 6*n*rare n := hδ.trans (by nlinarith [mul_nonneg (by positivity : 0 ≤ (n:ℝ)) hr])
  have hv := (mul_le_mul (show (R.card:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hslots) hδ'
    (by dsimp [pairRisk]; positivity) (by positivity)).trans (rare_volume n)
  have hz := (mul_le_mul (show (W.card:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hW)
    (show seedRisk D s l B+pairRisk D s k C B ≤ 6*n*rare n by linarith only [hε,hδ])
    (by dsimp [seedRisk,pairRisk]; positivity) (by positivity)).trans (rare_volume n)
  have hcall := a.seeded_call_bounds h R P (Subset.refl _) (slots_subset_padding a hn) hP t s k (2*n) l hs.2.1 hl
    (by positivity) hw hn hK
  apply weaken_call hcall
  · have hmL : M^2*L n ≤ D := by
      apply le_trans _ hl; dsimp [seedDraws]; have hh : 1 ≤ 32*512^2*28 := by decide
      nlinarith only [Nat.mul_le_mul_right (M^2*L n) hh]
    have hsample := sparse_sample_cost hM hD hn' hL hmL W.card
    change sampleCost P (2*n) k W.card (W.card*s*D) ≤ _ at hsample
    have hp : (P.card:ℝ) = 2*n*D := by simp [P,padding]
    have hdraw : expectedDraws P (2*n) W.card = W.card/(D:ℝ) := by unfold expectedDraws; rw [hp]; push_cast; field_simp
    have hsm : (s:ℝ)*(W.card/(D:ℝ)) ≤ W.card/M := by
      have hsl : s*M ≤ D := (Nat.mul_le_mul_left s (show M ≤ 256*M by omega)).trans (Nat.div_mul_le_self ..)
      rw [← mul_div_assoc]; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right (show (s:ℝ)*M ≤ D by exact_mod_cast hsl) (by positivity : 0 ≤ (W.card:ℝ))]
    have he : (2*(K:ℝ)*D)*(2*n*e) ≤ 2 := by
      have hu := mul_le_mul hmax hm (exp_pos _).le (by positivity)
      have hu' := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*(n:ℝ))
      change (K:ℝ)*D*e ≤ 2*(n:ℝ)^2*rare n at hu
      change 4*(n:ℝ)*((K:ℝ)*D*e) ≤ _ at hu'
      nlinarith only [hu',rare_volume n,mul_nonneg (by positivity : 0 ≤ (n:ℝ)^3) hr]
    have he' : 2*(W.card:ℝ)*seedRisk D s l B ≤ 1 := by
      have hh := mul_le_mul (show (W.card:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hW) hε
        (by dsimp [seedRisk]; positivity) (by positivity)
      nlinarith only [hh,rare_volume n,mul_nonneg (by positivity : 0 ≤ (n:ℝ)^3) hr]
    have hx : 2*(((2*n:ℕ):ℝ)^2/(P.card:ℝ)^2)*(W.card*D^2:ℕ) = 2*(W.card:ℝ) := by rw [hp]; push_cast; field_simp
    change (C.card:ℝ)+2*(sampleCost P (2*n) k W.card (W.card*s*D)+traversalCost true P (2*n) k n D s K W.card (2*n)) +
      2*(((2*n:ℕ):ℝ)^2/(P.card:ℝ)^2)*(W.card*D^2:ℕ)*seedRisk D s l B ≤ _
    rw [hx,traversalCost,if_pos rfl,hdraw]; push_cast
    change (C.card:ℝ)+2*(sampleCost P (2*n) k W.card (W.card*s*D) +
      (2*(2*(n:ℝ)+s*(W.card/(D:ℝ)))+2*(K*D)*(2*n*e)))+2*W.card*seedRisk D s l B ≤ _
    linarith only [hsample,hsm,he,he',hc',show (2:ℝ) ≤ n by exact_mod_cast hn2]
  · have hq : (C.card+B.card:ℝ)*(2*t) ≤ a.edges.length/(4*q:ℝ) := by
      apply (le_div_iff₀ (by positivity)).mpr
      have ht : 128*q*t ≤ D := Nat.mul_div_le .. 
      have hmul := Nat.mul_le_mul_left n ht
      have hh : (n:ℝ)*(128*q*t) ≤ n*D := by exact_mod_cast hmul
      have hf : (n:ℝ)*D ≤ 2*a.edges.length := by exact_mod_cast hden
      have ha := mul_le_mul_of_nonneg_right (show (C.card+B.card:ℝ) ≤ 4*n by linarith) (by positivity : 0 ≤ 2*(t:ℝ)*(4*q))
      nlinarith only [ha,hh,hf,show 0 ≤ (a.edges.length:ℝ) by positivity]
    change (1+l:ℝ)*W.card + ((2*(K*D)+(C.card+B.card)*(2*t):ℕ):ℝ) + R.card*pairRisk D s k C B ≤ _
    push_cast; linarith only [hq,hcap',hv]
  · exact (add_le_add (sparse_loss_bound (n := n) hpos hqM hD hDn W.card) hz).trans_eq (add_comm ..)
  · exact hδ

end OptimalSorting.Incidences.Array
