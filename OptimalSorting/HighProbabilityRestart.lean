import OptimalSorting.HighProbabilityTrial

namespace OptimalSorting.HighProbability
open Model FiniteProgram SampleCount
variable {n : ℕ} {G : Graph n} {α : Type}

/-- Observable physical query count, including failed attempts. -/
def measureQueries : FiniteProgram G α → ℕ → FiniteProgram G (α × ℕ)
  | .done x, q => .done (x,q)
  | .ask e k, q => .ask e (fun b => measureQueries (k b) (q+1))
  | .draw d hd k, q => .draw d hd (fun i => measureQueries (k i) q)

theorem measured_bound (p : FiniteProgram G α) (q : ℕ) :
    Ensures (fun v => v.2 ≤ q + maxQueries p) (measureQueries p q) := by
  induction p generalizing q with
  | done => simp [measureQueries,Ensures,maxQueries]
  | ask e k ih =>
    intro b
    apply ensures_mono _ (ih b (q+1))
    intro z hz
    have hb : maxQueries (k b) ≤ max (maxQueries (k false)) (maxQueries (k true)) := by
      cases b <;> first | exact le_max_left .. | exact le_max_right ..
    simp only [maxQueries]; omega
  | draw d hd k ih =>
    intro i
    apply ensures_mono _ (ih i q)
    intro z hz
    exact hz.trans (Nat.add_le_add_left (Finset.le_sup (f := fun j => maxQueries (k j)) (Finset.mem_univ i)) q)

theorem measured_value (h : Hidden G) (p : FiniteProgram G α) (q : ℕ) (f : α → ℝ) :
    mean h (measureQueries p q) (fun v => f v.1) = mean h p f := by
  induction p generalizing q with
  | done => rfl
  | ask e k ih => simpa [mean,eval,measureQueries] using ih (h.answer e) (q+1)
  | draw d hd k ih => exact congrArg average (funext (fun j => ih j q))

theorem measured_bind (p : FiniteProgram G α) (next : α → FiniteProgram G β) (q : ℕ) :
    measureQueries (p.bind next) q = (measureQueries p q).bind (fun v => measureQueries (next v.1) v.2) := by
  induction p generalizing q with
  | done => rfl
  | ask e k ih => simp [measureQueries,FiniteProgram.bind,ih]
  | draw d hd k ih => simp [measureQueries,FiniteProgram.bind,ih]

/-- The number of attempts is fixed independently of the requested exponent.
After exhaustion, the actual fallback program runs and charges its queries. -/
def restart (attempt : FiniteProgram G (Option α)) (rescue : FiniteProgram G α) : ℕ → FiniteProgram G α
  | 0 => rescue
  | k+1 => attempt.bind fun v => v.elim (restart attempt rescue k) FiniteProgram.done

theorem restart_exact (h : Hidden G) (attempt : FiniteProgram G (Option α)) (rescue : FiniteProgram G α)
    (truth : α) (certified : Sure h (fun o => ∀ x, o = some x → x = truth) attempt)
    (fallback : Sure h (· = truth) rescue) (k : ℕ) :
    Sure h (· = truth) (restart attempt rescue k) := by
  have bindSure {γ : Type} (p : FiniteProgram G γ) (f : γ → FiniteProgram G α)
      (post : γ → Prop) (hp : Sure h post p) (hf : ∀ v, post v → Sure h (· = truth) (f v)) :
      Sure h (· = truth) (p.bind f) := by
    induction p with
    | done => exact hf _ hp
    | ask e k ih => exact ih (h.answer e) hp
    | draw d hd k ih => exact fun j => ih j (hp j)
  induction k with
  | zero => exact fallback
  | succ k ih =>
    apply bindSure attempt _ _ certified
    intro v hv
    cases v with
    | none => exact ih
    | some x => exact hv x rfl

theorem restart_tail (h : Hidden G) (attempt : FiniteProgram G (Option α)) (rescue : FiniteProgram G α)
    (budget : ℕ) (cap : maxQueries attempt ≤ budget) (δ : ℝ) (hδ : 0 ≤ δ)
    (failure : mean h attempt (fun o => if o.isNone then 1 else 0) ≤ δ)
    (j k q : ℕ) (hj : j ≤ k) :
    mean h (measureQueries (restart attempt rescue k) q)
      (fun v => if q+j*budget < v.2 then 1 else 0) ≤ δ^j := by
  induction j generalizing k q with
  | zero =>
    rw [pow_zero]
    apply le_trans (b := mean h (measureQueries (restart attempt rescue k) q) (fun _ => (1:ℝ))) _ (mean_const ..).le
    apply eval_mono; intro v; split <;> norm_num
  | succ j ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [restart,measured_bind,mean_bind]
    let obs := fun v : α × ℕ => if q+(j+1)*budget < v.2 then (1:ℝ) else 0
    let charge := fun v : Option α × ℕ => δ^j * (if v.1.isNone then (1:ℝ) else 0)
    have hh : mean h (measureQueries attempt q) (fun v => mean h
        (measureQueries (v.1.elim (restart attempt rescue k) FiniteProgram.done) v.2) obs) ≤
        mean h (measureQueries attempt q) charge := by
      apply eval_mono_on
      apply ensures_mono _ (measured_bound attempt q)
      rintro ⟨o,b⟩ hb
      have bnd : b ≤ q+budget := hb.trans (Nat.add_le_add_left cap q)
      have threshold : b+j*budget ≤ q+(j+1)*budget := by rw [Nat.succ_mul]; omega
      cases o with
      | none =>
        change mean h (measureQueries (restart attempt rescue k) b) obs ≤ δ^j*1
        rw [mul_one]
        apply le_trans _ (ih k b (by omega))
        apply eval_mono
        intro v; dsimp [obs]
        split_ifs <;> norm_num; omega
      | some x =>
        change (if q+(j+1)*budget < b then (1:ℝ) else 0) ≤ δ^j*0
        have := Nat.le_add_right b (j*budget)
        simp [show ¬ q+(j+1)*budget < b by omega]
    apply hh.trans
    dsimp only [charge]
    rw [mean_scale,measured_value h attempt q (fun o => if o.isNone then 1 else 0), pow_succ]
    exact mul_le_mul_of_nonneg_left failure (pow_nonneg hδ _)

/-- With per-attempt failure at most 1/n, the first c attempts give the
n^(-c) tail at c times the per-attempt cap, including fallback. -/
theorem restart_inverse_power (h : Hidden G) (attempt : FiniteProgram G (Option α))
    (rescue : FiniteProgram G α) (C c : ℕ) (hc : c ≤ n)
    (cap : maxQueries attempt ≤ C*n*Phases.L n)
    (failure : mean h attempt (fun o => if o.isNone then 1 else 0) ≤ (n:ℝ)⁻¹) :
    mean h (measureQueries (restart attempt rescue n) 0)
      (fun v => if c*(C*n*Phases.L n) < v.2 then 1 else 0) ≤ ((n:ℝ)^c)⁻¹ := by
  simpa only [zero_add,inv_pow] using restart_tail h attempt rescue _ cap _ (by positivity) failure c n 0 hc

end OptimalSorting.HighProbability
