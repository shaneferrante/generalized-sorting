import OptimalSorting.DenseRates

namespace OptimalSorting.DenseBlock
open Finset Model FiniteProgram Dense Partial Phases PairParameters Real
variable {n : ℕ} {G : Graph n}

/-- The dense predictor uses only integer parameters derived from the entry
density and the public vertex count. -/
def densePredictor (F : Finset (Edge G)) : FiniteProgram G (Prediction G) :=
  let x := unitScale (F.card ⌈/⌉ n)
  block F (cutFactor*x^21) (x^7) (height (L n))

def denseQueries := 2*queryConstant+20+(8+2*sparseMaskConstant)*provisionalFactor

theorem dense_subset (F : Finset (Edge G)) :
    Ensures (fun p => p.pending ⊆ F) (densePredictor F) := block_subset .. 

/-- Lemma 2 of the December 2 proof for the concrete finite-uniform program. -/
theorem dense_predictor (h : Hidden G) (F : Finset (Edge G)) (hn : 2 ≤ n)
    (active : denseThreshold*(L n)^6 ≤ F.card ⌈/⌉ n) :
    let b := B (height (L n))
    let q := Q (height (L n))
    let p := densePredictor F
    mean h p (fun z => (z.pending.card:ℝ)) ≤ F.card/(q:ℝ) ∧
    mean h p (fun z => (mistakes h F z:ℝ)) ≤ leafConstant*(n:ℝ)*b ∧
    cost h p ≤ denseQueries*(n:ℝ)*b := by
  let d := F.card ⌈/⌉ n
  let x := unitScale d
  let b := B (height (L n))
  let q := Q (height (L n))
  let M := x^7
  let cut := cutFactor*x^21
  let l := seedDraws n M
  let W := provisionalFactor*n*M
  let w := (b:ℝ)*(stageErrorConstant*n*(d:ℝ)^(1/7:ℝ))
  obtain ⟨_,hdn,hfd⟩ := density_bounds F (by omega)
  obtain ⟨hmin,hL,hr,hq4,hq,hb,hlog⟩ := dense_parameters hn hdn active
  have hx : 1 ≤ x := (by decide : 1 ≤ minScale).trans hmin
  obtain ⟨hcut,hl,hprep,hsqrt⟩ := cutoff_bounds hx hL
  obtain ⟨hcost,hvol,herr⟩ := block_bounds h F cut M (height (L n)) hn hr hq hcut hl hlog hprep hsqrt
  have hd2 : 2 ≤ d := (show 2 ≤ denseThreshold from (show 2 ≤ minScale by decide).trans (Nat.le_pow (by decide : 0 < 42))).trans
    ((Nat.le_mul_of_pos_right _ (pow_pos (show 0 < L n from (by have := two_le_L hn; omega)) 6)).trans active)
  obtain ⟨hdu,hud⟩ := unit_bounds (show 0 < d by omega)
  have hnfd : n*d ≤ 2*F.card := by
    have hh := Nat.mul_le_mul_left n hd2
    change n*d ≤ F.card+n at hfd
    omega
  have hxR : 0 < (x:ℝ) := by exact_mod_cast hx
  have hM : 0 < (M:ℝ) := by dsimp only [M,Nat.cast_pow]; positivity
  have hqR : (4:ℝ) ≤ q := by exact_mod_cast hq4
  have hqpos : 0 < (q:ℝ) := by linarith
  have hpow : (d:ℝ)^(1/7:ℝ) ≤ (x:ℝ)^6 := calc
    _ ≤ ((x:ℝ)^42)^(1/7:ℝ) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdu) (by norm_num)
    _ = _ := by rw [← Real.rpow_natCast_mul hxR.le]; norm_num
  have hw : w ≤ W := calc
    _ ≤ (7*(x:ℝ))*(stageErrorConstant*n*(x:ℝ)^6) :=
      mul_le_mul (by exact_mod_cast hb) (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity) (by positivity)
    _ = _ := by dsimp [W,M,provisionalFactor]; push_cast; ring
  have hs := volume_slack (n := n) (b := b) (q := q) (l := l) (by omega : 1 ≤ n) hmin hq hb hl hud
  let v := 2*n*cut+2*b*(1024*n*q+n*cut+(1+l)*W+1)
  have hs' : 8*q*v ≤ 2*F.card := hs.trans hnfd
  have hvr : (v:ℝ) ≤ F.card/(4*(q:ℝ)) := (le_div_iff₀ (by positivity)).mpr (by
    have hh : 8*(q:ℝ)*v ≤ 2*F.card := by exact_mod_cast hs'
    linarith only [hh])
  have hsl : 4*(n:ℝ)*cut/3+(2*b:ℝ)*(1024*n*q+n*cut+(1+l:ℝ)*w+1) ≤ v := by
    have h₁ := mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ 1+l)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*(b:ℝ))
    dsimp only [v]; push_cast; linarith only [h₂,show (0:ℝ) ≤ n*cut by positivity]
  have h4 : (4:ℝ)^b = (q:ℝ)^2 := by
    change _ = ((2^b:ℕ):ℝ)^2
    push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hf4 : (F.card:ℝ)/(4:ℝ)^b ≤ F.card/(4*(q:ℝ)) := by
    rw [h4]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hqR hqpos.le])
  constructor
  · change _ ≤ F.card/(q:ℝ)
    apply hvol.trans
    change F.card/(4:ℝ)^b + 4*(n:ℝ)*cut/3 + F.card/(2*q:ℝ) +
      (2*b:ℝ)*(1024*n*q+n*cut+(1+l:ℝ)*w+1) ≤ _
    have he : (F.card:ℝ)/(4*q)+F.card/(2*q:ℝ)+F.card/(4*q:ℝ) = F.card/(q:ℝ) := by ring
    linarith only [hsl,hvr,hf4,he]
  refine ⟨herr,hcost.trans ?_⟩
  have hratio : w/(M:ℝ) ≤ provisionalFactor*n := (div_le_iff₀ hM).mpr (hw.trans_eq (by dsimp only [W]; push_cast; ring))
  change b*(2*queryConstant*(n:ℝ)) + b*(20*n+(8+2*sparseMaskConstant:ℝ)*(w/M)) ≤ _
  calc
    _ ≤ b*(2*queryConstant*(n:ℝ)) + b*(20*n+(8+2*sparseMaskConstant:ℝ)*(provisionalFactor*n)) := by gcongr
    _ = _ := by unfold denseQueries; push_cast; ring

end OptimalSorting.DenseBlock
