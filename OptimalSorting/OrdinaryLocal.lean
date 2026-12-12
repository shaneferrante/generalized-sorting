import OptimalSorting.PartialProgram
import OptimalSorting.OrdinaryRates

namespace OptimalSorting.Partial
open Finset Model Incidences Incidences.Array FiniteProgram PairParameters Phases Real
variable {n : ℕ} {G : Graph n} (a : Incidences.Array G)

def fixedQueries := 2*flagDraws + 16*ordinaryDivisor + 6
def maskQueries := 4+4*ordinaryMaskConstant

/-- The ordinary-pair guarantees in Section 5, specialized to the actual
integer rate 1/u and padded witness space. These hold at every entry history. -/
theorem ordinary_local (h : Hidden G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (u : ℕ) (hu : 0 < u)
    (hun : u ≤ n) (hDn : a.width ≤ n) (hn : a.edges.length ≤ n*a.width)
    (hD : 2*ordinaryDivisor ≤ a.width) (hL : 896*L n ≤ a.width/ordinaryDivisor) (hn2 : 2 ≤ n) :
    let D := a.width
    let t := D/ordinaryDivisor
    let P := padding n D
    let hw : 0 < D := by dsimp only [D]; exact lt_of_lt_of_le (by decide : 0 < 2*ordinaryDivisor) hD
    let hP : P.Nonempty := ⟨0,mem_range.mpr (by dsimp only [D] at hw; have := hu.trans_le hun; positivity)⟩
    let W := a.allBad h R hr false (2*t)
    let K := (2*n) ⌈/⌉ (t+1)
    CallBounds h (a.ordinaryCall R P hr hP t K (maskDraws n D t) (trials n u) flagDraws hw) R W
      (fixedQueries*n + 8*(W.card/(u:ℝ)^2) + maskQueries*L n*(W.card/((u:ℝ)*D)))
      (512*ordinaryDivisor*(W.card:ℝ) + R.card*(1/(2:ℝ)^64) + 8*n*ordinaryDivisor + 8*n*t + 1)
      (1+1400*ordinaryDivisor*(n:ℝ)*u*log (2+W.card/((u:ℝ)*n))) (4*n*rare n) := by
  let D := a.width
  let t := D/ordinaryDivisor
  let P := padding n D
  let k := maskDraws n D t
  let N := trials n u
  let K := (2*n) ⌈/⌉ (t+1)
  let W := a.allBad h R hr false (2*t)
  let C := a.columns R false
  let B := a.columns R true
  have hw : 0 < D := (by decide : 0 < 2*ordinaryDivisor).trans_le hD
  have hP : P.Nonempty := ⟨0,mem_range.mpr (by have := hu.trans_le hun; positivity)⟩
  have hW : W ⊆ R := a.eligible_subset h R _ hr false (2*t) _
  have hN := (trials_bounds hu hun).2.2
  have hpos := (two_le_L hn2).trans' (by decide : 1 ≤ 2)
  obtain ⟨ht,hscale⟩ := width_quota hD
  obtain ⟨_,hhi,hK⟩ := star_budget (show 0 < ordinaryDivisor by decide) hw hDn
  have hp := hr.trans (slots_subset_padding a hn)
  have hc : C.card ≤ 2*n := a.copies R hr true hw hn
  have hb : B.card ≤ 2*n := a.copies R hr false hw hn
  have hc' : (C.card:ℝ) ≤ 2*n := by exact_mod_cast hc
  have hb' : (B.card:ℝ) ≤ 2*n := by exact_mod_cast hb
  have hwgt : (K:ℝ)*D ≤ 4*n*ordinaryDivisor := by rw [mul_comm]; exact_mod_cast hhi
  have hslots : R.card ≤ n^2 := calc
    _ ≤ a.allSlots.card := card_le_card hr
    _ = a.edges.length := card_range _
    _ ≤ _ := hn.trans ((Nat.mul_le_mul_left n hDn).trans_eq (by ring))
  have hr' : (R.card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hslots
  have hW' : (W.card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (card_le_card hW).trans hslots
  have hδ : pairRisk D t k C B ≤ 4*n*rare n :=
    mul_le_mul (by linarith only [hc',hb']) (mask_tail n D t hw ht) (exp_pos _).le (by positivity)
  have hε : flagRisk D t flagDraws B ≤ 2*n*rare n :=
    mul_le_mul hb' (ordinary_row_tail n D hD hL) (exp_pos _).le (by positivity)
  have hrare : 0 ≤ rare n := by dsimp [rare]; positivity
  have hbad : flagRisk D t flagDraws B + pairRisk D t k C B ≤ 6*n*rare n := by linarith only [hδ,hε]
  have herr := (mul_le_mul hW' hbad (by dsimp [flagRisk,pairRisk]; positivity) (by positivity)).trans (rare_volume n)
  have hfail : (R.card:ℝ)*pairRisk D t k C B ≤ 1 :=
    (mul_le_mul hr' (hδ.trans (by nlinarith [mul_nonneg (by positivity : 0 ≤ (n:ℝ)) hrare]))
      (by dsimp [pairRisk]; positivity) (by positivity)).trans (rare_volume n)
  have hcall := a.ordinary_call_bounds h R P hr hp hP t k N flagDraws ht hN hw hn hK
  apply weaken_call hcall
  · have hsample := ordinary_sample_cost (D := D) hu hun hD hpos W.card
    have hscreen := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg flagDraws : (0:ℝ) ≤ flagDraws)
    change (flagDraws:ℝ)*C.card+2*(sampleCost P N k W.card (W.card*D^2)+((2*(K*D):ℕ):ℝ)) ≤ _
    change sampleCost P N k W.card (W.card*D^2) ≤ _ at hsample
    unfold fixedQueries maskQueries
    push_cast
    linarith only [hsample,hscreen,hwgt]
  · have hφ := mul_le_mul_of_nonneg_left (flag_tail D hD) (by positivity : (0:ℝ) ≤ R.card)
    have hscale' : (D:ℝ) ≤ 2*ordinaryDivisor*t := by exact_mod_cast hscale
    have hscr : 256*(D:ℝ)*W.card/t ≤ 512*ordinaryDivisor*(W.card:ℝ) :=
      (div_le_iff₀ (by exact_mod_cast ht)).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hscale' (by positivity : 0 ≤ (W.card:ℝ))])
    have hquota := mul_le_mul_of_nonneg_right (show (C.card+B.card:ℝ) ≤ 4*n by linarith) (by positivity : 0 ≤ 2*(t:ℝ))
    change _ + R.card*flagError D t flagDraws + ((2*(K*D)+(C.card+B.card)*(2*t):ℕ):ℝ) +
      R.card*pairRisk D t k C B ≤ _
    change (R.card:ℝ)*flagError D t flagDraws ≤ _ at hφ
    push_cast; linarith only [hφ,hscr,hquota,hwgt,hfail]
  · have hh := fixed_loss_bound (D := D) hu hun hw hDn W.card
    exact (add_le_add hh herr).trans_eq (add_comm ..)
  · exact hδ

end OptimalSorting.Partial
