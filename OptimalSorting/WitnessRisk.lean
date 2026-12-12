import OptimalSorting.Thinning

namespace OptimalSorting.SampleCount
open Finset Real

/-- The deterministic output loss on the population E; rejection contributes zero. -/
def loss (g : Search) (E : Finset ℕ) (K : ℕ) (I : Finset ℕ) : ℕ :=
  if (g.selected I).card ≤ K then
    E.card - (populationCover g E (g.selected I) (g.canonical (g.selected I) I)).card
  else 0

theorem loss_le (g : Search) (E : Finset ℕ) (K : ℕ) (I : Finset ℕ) :
    loss g E K I ≤ E.card := by unfold loss; split <;> omega

theorem average_le_const {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ a, f a ≤ c) : average f ≤ c := by
  simpa using uniform_split f c c h hc ∅ (fun a _ => h a)

private theorem log_ratio_decreases {k a b : ℝ} (hk : 0 < k) (ha : k ≤ a) (hb : a ≤ b) :
    (1+log (4*b/k))/b ≤ (1+log (4*a/k))/a := by
  have hap : 0 < a := hk.trans_le ha
  have hbp : 0 < b := hap.trans_le hb
  have hlog : 0 ≤ log (4*a/k) := log_nonneg ((le_div_iff₀ hk).mpr (by linarith))
  have he : 4*b/k = (4*a/k)*(b/a) := by field_simp
  rw [he, log_mul (by positivity) (by positivity), div_le_div_iff₀ hbp hap]
  have hh := Real.log_le_sub_one_of_pos (div_pos hbp hap)
  have : a * log (b/a) ≤ b-a := by
    have := mul_le_mul_of_nonneg_left hh hap.le
    field_simp at this
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hb hlog]

private theorem cond_bound_simplify {k m : ℝ} (hk : 1 ≤ k) (hm : 2*k ≤ m) :
    (log m + k*(1+log (4*m/k)))/(m-k) + 1/m ≤ 5*k*((1+log (4*m/k))/m) := by
  have hk' : 0 < k := by linarith
  have hm' : 0 < m := by linarith
  have hd : 0 < m-k := by linarith
  have hl : 0 ≤ log (4*m/k) := log_nonneg ((le_div_iff₀ hk').mpr (by linarith))
  have hlog : log m ≤ k*(1+log (4*m/k)) := by
    have he : m = k*(m/k) := by field_simp
    calc
      log m = log k + log (m/k) := by conv_lhs => rw [he, log_mul (by positivity) (by positivity)]
      _ ≤ k + log (4*m/k) := add_le_add (by linarith [log_le_sub_one_of_pos hk'])
        (log_le_log (by positivity) (by gcongr; linarith))
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hk hl]
  have hmden : 1/(m-k) ≤ 2/m := (div_le_div_iff₀ hd hm').mpr (by linarith)
  have hstep : (log m + k*(1+log (4*m/k)))/(m-k) ≤ 4*k*((1+log (4*m/k))/m) := by
    calc
      _ ≤ (2*k*(1+log (4*m/k))) * (1/(m-k)) := by rw [mul_one_div]; gcongr; linarith
      _ ≤ (2*k*(1+log (4*m/k))) * (2/m) := by gcongr
      _ = _ := by ring
  have : 1/m ≤ k*((1+log (4*m/k))/m) := by
    rw [← mul_div_assoc]; gcongr; nlinarith [mul_nonneg hk'.le hl]
  linarith

set_option maxHeartbeats 800000 in
/-- Unconditional one-search risk under the actual padded-slot iid experiment.
N is the number of draws, P the padded slots and E the eligible mistakes. Thus
|P|/N is the draft's D/p up to its rounding convention. -/
theorem uncovered_eligible_mistakes (g : Search) (P E : Finset ℕ) (hE : E ⊆ P)
    (hP : P.Nonempty) (leftRank rightRank : ℕ → ℕ)
    (hbad : ∀ i ∈ E, rightRank (g.col i) < leftRank (g.row i))
    (hgood : ∀ u y, u ∈ g.good y → leftRank u < rightRank y)
    (hreal : ∀ i ∈ E, g.row i ∈ g.neighbors (g.col i)) (K N : ℕ) (hK : 0 < K) (hN : 0 < N) :
    let μ := (N:ℝ) * (E.card / (P.card : ℝ))
    padded P E N (fun I => (loss g E K I : ℝ)) ≤
      28 * (P.card / (N:ℝ)) * K * (1+log (4 + μ/K)) := by
  intro μ
  let V : ℝ := E.card
  let p : ℝ := E.card / (P.card : ℝ)
  let k : ℝ := 2*K
  let L := 1+log (4+μ/K)
  have hP' : 0 < (P.card : ℝ) := by exact_mod_cast hP.card_pos
  have hN' : 0 < (N:ℝ) := by positivity
  have hK' : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hk : 1 ≤ k := by dsimp [k]; linarith
  have hp : 0 ≤ p := by positivity
  have hp' : p ≤ 1 := (div_le_one hP').mpr (by exact_mod_cast Finset.card_le_card hE)
  have hμ : 0 ≤ μ := mul_nonneg hN'.le hp
  have hL : 1 ≤ L := by
    have := log_nonneg (show 1 ≤ 4+μ/(K:ℝ) by linarith [div_nonneg hμ (by positivity : 0 ≤ (K:ℝ))])
    dsimp [L]; linarith
  have hscale : μ * (P.card / (N:ℝ)) = V := by dsimp [μ,V]; field_simp
  let F := fun m => average (fun w : Tape m E => (loss g E K (observed E w) : ℝ))
  have hFV (m : ℕ) : F m ≤ V := average_le_const _ _ (by positivity)
    (fun w => Nat.cast_le.mpr (loss_le g E K (observed E w)))
  have hscale' : 0 ≤ P.card / (N:ℝ) := by positivity
  by_cases hsmall : μ < 4*k
  · have hcost : padded P E N (fun I => (loss g E K I : ℝ)) ≤ V :=
      average_le_const _ _ (by positivity) (fun w => Nat.cast_le.mpr (loss_le g E K _))
    apply hcost.trans
    change V ≤ 28 * (P.card / (N:ℝ))*K*L
    have hvol := mul_le_mul_of_nonneg_right hsmall.le hscale'
    rw [hscale] at hvol
    have hpos : 0 ≤ (P.card / (N:ℝ))*(K:ℝ) := by positivity
    dsimp [k] at hvol
    nlinarith [mul_le_mul_of_nonneg_left hL hpos]
  have hμp : 0 < μ := by linarith
  have hVpos : 0 < V := by rw [← hscale]; exact mul_pos hμp (div_pos hP' hN')
  have hv : E.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hVpos)
  rw [thinning P E hE hP hv]
  change bin p N F ≤ 28 * (P.card / (N:ℝ)) * K * L
  let base := 10 * (V/μ) * k * L
  let c := 4*V/μ^2
  have hbase : 0 ≤ base := by dsimp [base]; positivity
  have hc : 0 ≤ c := by positivity
  have hpoint (m : ℕ) : F m ≤ base + c*((m:ℝ)-μ)^2 := by
    by_cases hm : μ/2 ≤ (m:ℝ)
    · have h2km : 2*k ≤ (m:ℝ) := by linarith
      have h4 : 4*K ≤ m := by dsimp [k] at h2km; exact_mod_cast (by linarith : (4:ℝ)*K ≤ m)
      have hcond := conditional_missed_bound g E leftRank rightRank hbad hgood hreal K hK h4
      have hcast : ((2*K:ℕ):ℝ) = k := by simp [k]
      rw [hcast] at hcond
      change F m ≤ V * ((log m+k*(1+log (4*m/k))) / ((m:ℝ)-k) + 1/m) at hcond
      have hrate := log_ratio_decreases (by linarith : 0 < k) (by linarith : k ≤ μ/2) hm
      have hlog : 1 + log (4*(μ/2)/k) ≤ L := by
        dsimp [k,L]
        gcongr
        have : (0:ℝ) < K := by positivity
        field_simp; linarith
      have hbound : F m ≤ base := calc
        _ ≤ V*(5*k*((1+log (4*m/k))/m)) :=
          hcond.trans (mul_le_mul_of_nonneg_left (cond_bound_simplify hk h2km) hVpos.le)
        _ ≤ V*(5*k*(L/(μ/2))) := by
          apply mul_le_mul_of_nonneg_left _ hVpos.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hrate.trans (div_le_div_of_nonneg_right hlog (by positivity))
        _ = base := by dsimp [base]; ring
      exact hbound.trans (le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _)))
    · have hd : μ/2 ≤ μ-(m:ℝ) := by linarith
      have hd2 : (μ/2)^2 ≤ ((m:ℝ)-μ)^2 := by
        nlinarith [sq_nonneg (μ/2-(m:ℝ)), mul_nonneg hμ (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hm)))]
      have hscale2 : c*(μ/2)^2 = V := by dsimp [c]; field_simp; ring
      exact (hFV m).trans (by nlinarith [mul_le_mul_of_nonneg_left hd2 hc])
  have hh := bin_mono p hp hp' N F _ hpoint
  rw [bin_add, bin_const, bin_mul, bin_square] at hh
  change _ ≤ base + c*(((N:ℝ)*p)*(1-p) + (N*p-μ)^2) at hh
  have he : (N:ℝ)*p = μ := rfl
  rw [he, sub_self] at hh
  have he' : V/μ = P.card / (N:ℝ) := (div_eq_iff hμp.ne').mpr (by linarith [hscale])
  have he2 : c*μ = 4*(V/μ) := by dsimp [c]; field_simp
  have hTail : c*(μ*(1-p)) ≤ c*μ := by gcongr; nlinarith [mul_nonneg hμ hp]
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at hh
  apply hh.trans
  dsimp only [base]
  rw [← he']
  have hLk := mul_le_mul_of_nonneg_left hL (show 0 ≤ (V/μ)*K by positivity)
  dsimp only [k]
  nlinarith [mul_le_mul_of_nonneg_left hK' (show 0 ≤ V/μ by positivity)]

end OptimalSorting.SampleCount
