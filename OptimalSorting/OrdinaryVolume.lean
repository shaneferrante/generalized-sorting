import OptimalSorting.OrdinaryScreen

namespace OptimalSorting.Incidences.Array
open Finset Model SampleCount SearchProgram Layout Mask CrossCost Independent

variable {n : ℕ} {G : Graph n} (a : Array G)

theorem flag_probability (h : Hidden G) (R : Finset ℕ) (hr : R ⊆ a.allSlots)
    (q y t k : ℕ) (hw : 0 < a.width) :
    let b := badDegree (a.allBad h R hr false q) (a.code true) y
    let ε := Real.exp (-(k:ℝ)*(t/(96*a.width:ℝ))/80)
    let f := fun w : Tape k (Fin a.width) => flagBit h (a.columnSlot R hr false q y) t w
    (256*b ≤ t → average (fun w => if f w then (1:ℝ) else 0) ≤ ε) ∧
      (t ≤ 2*b → average (fun w => if f w then (0:ℝ) else 1) ≤ ε) := by
  have hh := flag_errors (k := k) hw h (a.columnSlot R hr false q y) t
  dsimp only at hh
  rw [a.column_degree h R hr false q y hw] at hh
  exact hh

/-- The original bad degree of a column is charged once for each remaining slot
at that column. Each column has at most D such slots. -/
theorem sum_bad_degree (W R : Finset ℕ) (hr : R ⊆ a.allSlots) (hW : W ⊆ R)
    (rev : Bool) (hw : 0 < a.width) :
    ∑ j ∈ R, badDegree W (a.code rev) (a.code rev j) ≤ a.width*W.card := by
  let col := a.code rev
  let C := R.image col
  let b := badDegree W col
  have hc (y : ℕ) : (R.filter (col · = y)).card ≤ a.width :=
    DegreeSplit.degree_le a.allSlots R hr (a.vertex rev) hw y
  have hs : ∑ y ∈ C, b y = W.card :=
    (card_eq_sum_card_fiberwise (f := col) (fun j hj => mem_image_of_mem _ (hW hj))).symm
  have hm (j : ℕ) (hj : j ∈ R) : col j ∈ C := mem_image_of_mem _ hj
  calc
    (∑ j ∈ R, b (col j)) = ∑ y ∈ C, ∑ j ∈ R with col j = y, b (col j) :=
      (sum_fiberwise_of_maps_to hm _).symm
    _ = ∑ y ∈ C, (R.filter (col · = y)).card*b y := by
      apply sum_congr rfl
      intro y _
      calc
        _ = ∑ j ∈ R with col j = y, b y := sum_congr rfl fun j hj => congrArg b (mem_filter.mp hj).2
        _ = _ := by simp
    _ ≤ ∑ y ∈ C, a.width*b y := sum_le_sum fun y _ => Nat.mul_le_mul_right _ (hc y)
    _ = _ := by rw [← mul_sum,hs]

/-- Equation (4) for the deferred edges of the physical screening program.
Here |R| ≤ 2nD, giving the paper's additive 2nDε term. -/
theorem ordinary_deferred (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R : Finset ℕ)
    (hr : R ⊆ a.allSlots) (q t k : ℕ) (hw : 0 < a.width) (ht : 0 < t)
    (d : Tape k (Fin a.width)) :
    let C := a.columns R false
    let W := a.allBad h R hr false q
    let ε := Real.exp (-(k:ℝ)*(t/(96*a.width:ℝ))/80)
    average (fun w : C → Tape k (Fin a.width) =>
      ((R \ (run h bits (a.ordinaryScreen R hr q t (extend C w d)) i).value).card:ℝ)) ≤
      256*a.width*W.card/(t:ℝ) + R.card*ε := by
  letI : Nonempty (Fin a.width) := Fin.pos_iff_nonempty.mp hw
  let C := a.columns R false
  let W := a.allBad h R hr false q
  let b := badDegree W (a.code true)
  let ε := Real.exp (-(k:ℝ)*(t/(96*a.width:ℝ))/80)
  let f := fun j (w : C → Tape k (Fin a.width)) =>
    flagBit h (a.columnSlot R hr false q (a.code true j)) t ((extend C w d) (a.code true j))
  have hcard (w : C → Tape k (Fin a.width)) :
      ((R \ (run h bits (a.ordinaryScreen R hr q t (extend C w d)) i).value).card:ℝ) =
        ∑ j ∈ R, (if f j w then (1:ℝ) else 0) := by
    rw [(a.ordinaryScreen_run h bits i R hr q t _).1]
    have he : R \ a.screeningRemainder h R hr q t (extend C w d) = R.filter fun j => f j w := by
      ext j; by_cases hj : j ∈ R <;> simp [screeningRemainder,hj,f]
    rw [he,card_filter,Nat.cast_sum]; simp
  have heach (j : ℕ) (hj : j ∈ R) : average (fun w => if f j w then (1:ℝ) else 0) ≤
      (256/t:ℝ)*b (a.code true j)+ε := by
    have hy : a.code true j ∈ C := mem_image_of_mem _ hj
    let y : C := ⟨_,hy⟩
    let g := fun v : Tape k (Fin a.width) => if flagBit h (a.columnSlot R hr false q y) t v then (1:ℝ) else 0
    have hm : average (fun w => if f j w then (1:ℝ) else 0) = average g := by
      simpa [g,f,extend,hy,y] using marginal y g
    rw [hm]
    by_cases hsmall : 256*b (a.code true j) ≤ t
    · have hh := (a.flag_probability h R hr q y t k hw).1 hsmall
      exact hh.trans (le_add_of_nonneg_left (by positivity))
    · have ht' : 0 < (t:ℝ) := by positivity
      have hb : (t:ℝ) ≤ 256*b (a.code true j) := by exact_mod_cast (Nat.le_of_not_ge hsmall)
      have hscale : 1 ≤ (256/t:ℝ)*b (a.code true j) := by
        rw [div_mul_eq_mul_div,le_div_iff₀ ht']; simpa using hb
      have hu := average_mono g (fun _ => (1:ℝ)) (fun _ => by dsimp [g]; split <;> norm_num)
      rw [average_const] at hu
      exact hu.trans (hscale.trans (le_add_of_nonneg_right (Real.exp_pos _).le))
  change average (fun w : C → Tape k (Fin a.width) => ((R \ (run h bits (a.ordinaryScreen R hr q t (extend C w d)) i).value).card:ℝ)) ≤ 256*a.width*W.card/(t:ℝ) + R.card*ε
  simp_rw [hcard]
  rw [average_sum]
  apply (sum_le_sum heach).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add_right
  have hh : (∑ j ∈ R, (b (a.code true j):ℝ)) ≤ a.width*(W.card:ℝ) := by
    exact_mod_cast a.sum_bad_degree W R hr (a.eligible_subset h R _ hr false q _) true hw
  calc
    _ ≤ (256/(t:ℝ))*(a.width*W.card) := by gcongr
    _ = _ := by ring

end OptimalSorting.Incidences.Array
