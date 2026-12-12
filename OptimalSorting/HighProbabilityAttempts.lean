import OptimalSorting.IdealSorting

/-! Global attempt budget for validated, adaptive phases.
The rank counts local successes still needed. A failed validation may contaminate
later states, so the induction charges the first unsafe transition immediately. -/
namespace OptimalSorting.HighProbability
open Model FiniteProgram Phases
variable {n : ℕ} {G : Graph n} {σ : Type}

def advance (step : σ → FiniteProgram G σ) : ℕ → σ → FiniteProgram G σ
  | 0, s => .done s
  | t+1, s => (step s).bind (advance step t)

private def potential (rank : σ → ℕ) (s : σ) : ℝ :=
  if rank s = 0 then 0 else (2:ℝ)^(rank s)

theorem adaptive_attempts (h : Hidden G) (step : σ → FiniteProgram G σ)
    (safe : σ → Prop) [DecidablePred safe] (rank : σ → ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (leak : ∀ s, safe s → mean h (step s) (fun x => if safe x then 0 else 1) ≤ δ)
    (monotone : ∀ s, safe s → Ensures (fun x => safe x → rank x ≤ rank s) (step s))
    (retry : ∀ s, safe s → 0 < rank s →
      mean h (step s) (fun x => if safe x ∧ rank x = rank s then 1 else 0) ≤ 1/2)
    (t : ℕ) (s : σ) (hs : safe s) :
    mean h (advance step t s) (fun x => if safe x ∧ rank x = 0 then 0 else 1) ≤
      t*δ + (3/4:ℝ)^t * (if rank s = 0 then 0 else (2:ℝ)^rank s) := by
  classical
  let obs := fun x : σ => if safe x ∧ rank x = 0 then (0:ℝ) else 1
  let V := potential rank
  have unitBound (p : FiniteProgram G σ) : mean h p obs ≤ 1 := by
    rw [← mean_const h p 1]
    exact eval_mono h 0 _ _ (by intro x; dsimp [obs]; split <;> norm_num) p
  have drift (s : σ) (hs : safe s) :
      mean h (step s) (fun x => if safe x then V x else 0) ≤ 3/4 * V s := by
    have mono := monotone s hs
    by_cases hz : rank s = 0
    · have hh := eval_mono_on h 0 (fun x => if safe x then V x else 0) (fun _ => 0) (step s)
        (ensures_mono _ mono (by
          intro x hx
          by_cases hx' : safe x
          · have z : rank x = 0 := Nat.eq_zero_of_le_zero (hz ▸ hx hx')
            simp [V,potential,z,hx']
          · simp [hx']))
      change mean h _ _ ≤ mean h _ _ at hh
      simpa [V,potential,hz,mean_const] using hh
    · let r := rank s - 1
      have eq : rank s = r+1 := by dsimp [r]; omega
      let a : ℝ := 2^r
      have ha : 0 ≤ a := by positivity
      have hh := eval_mono_on h 0 (fun x => if safe x then V x else 0)
        (fun x => a + a*(if safe x ∧ rank x = rank s then 1 else 0)) (step s)
        (ensures_mono _ mono (by
          intro x hx
          by_cases ok : safe x
          · by_cases same : rank x = rank s
            · simp [ok,same,V,potential,eq,a,pow_succ]; ring_nf; rfl
            · have lower : rank x ≤ r := by have := hx ok; omega
              have bound := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) lower
              simp only [ok,same,and_false,if_false,if_true,mul_zero,add_zero,V,potential]
              split <;> first | exact ha | exact bound
          · simp [ok,ha]))
      change mean h _ _ ≤ mean h _ _ at hh
      rw [mean_add,mean_const,mean_scale] at hh
      have prob := mul_le_mul_of_nonneg_left (retry s hs (Nat.pos_of_ne_zero hz)) ha
      have vs : V s = a*2 := by simp [V,potential,eq,a,pow_succ]
      rw [vs]
      linarith
  change mean h (advance step t s) obs ≤ t*δ + (3/4:ℝ)^t * V s
  induction t generalizing s with
  | zero =>
    by_cases hz : rank s = 0
    · simp [advance,mean,eval,obs,hs,V,potential,hz]
    · simpa [advance,mean,eval,obs,hs,V,potential,hz] using (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := rank s))
  | succ t ih =>
    let factor : ℝ := (3/4:ℝ)^t
    have hf : 0 ≤ factor := by positivity
    have ht : 0 ≤ (t:ℝ)*δ := by positivity
    rw [advance,mean_bind]
    have hh := eval_mono h 0 _ (fun x => (t:ℝ)*δ + (if safe x then 0 else 1) +
        factor*(if safe x then V x else 0)) (fun x => by
      by_cases ok : safe x
      · simpa [ok,factor] using ih x ok
      · simp [ok]; linarith [unitBound (advance step t x)]) (step s)
    change mean h _ _ ≤ mean h _ _ at hh
    rw [mean_add,mean_add,mean_const,mean_scale] at hh
    have weighted := mul_le_mul_of_nonneg_left (drift s hs) hf
    change _ ≤ (t+1:ℕ)*δ + (3/4:ℝ)^(t+1)*V s
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    dsimp [factor] at *
    linarith [leak s hs]

/-- Making a constant multiple of L attempts suffices for inverse-polynomial
exhaustion probability, even when the next call depends on all previous draws. -/
theorem attempt_budget (a c l n : ℕ) (hn : n+2 ≤ 2^l) :
    (3/4:ℝ)^(4*(a+c)*l) * 2^(a*l) ≤ ((n+2:ℝ)^c)⁻¹ := by
  have contraction : (3/4:ℝ)^4 ≤ 2⁻¹ := by norm_num
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (3/4)^4) contraction ((a+c)*l)
  rw [← pow_mul] at hp
  have hg : (n+2:ℝ) ≤ (2:ℝ)^l := by exact_mod_cast hn
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (n+2:ℝ)) hg c
  calc
    _ ≤ ((2:ℝ)⁻¹)^((a+c)*l) * 2^(a*l) := by rw [Nat.mul_assoc]; gcongr
    _ = (((2:ℝ)^l)^c)⁻¹ := by
      rw [inv_pow,add_mul,pow_add,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one,← pow_mul,Nat.mul_comm l c]
    _ ≤ _ := inv_le_inv₀ (by positivity) (by positivity) |>.mpr hpow

end OptimalSorting.HighProbability
