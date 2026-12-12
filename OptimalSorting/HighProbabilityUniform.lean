import OptimalSorting.HighProbabilityPrediction
import Mathlib.Analysis.SpecificLimits.Normed

namespace OptimalSorting.HighProbability
open Model FiniteProgram FairCompiler GeneralizedSorting Phases Filter SampleCount
variable {n : ℕ} {G : Graph n} {α β : Type}

def budgetFactor := predictionQueryFactor+2*predictionErrorFactor+20
def ideal (G : Graph n) := withFallback (completeAttempt (Repair.allEdges G)) (predictionErrorFactor*n*L n)
def sorter (G : Graph n) : Program G (List (Vertex n)) :=
  if largeInput n then compile (fallback G) (ideal G) (n+32) else fallback G

theorem sorter_exact (h : Hidden G) (bits : ℕ → Bool) (offset : ℕ) :
    (run h bits (sorter G) offset).value = h.order := by
  unfold sorter; split
  · exact compile_exact h _ _ bits _ (withFallback_exact ..) (fun j => by rw [fallback_exact]) _ _
  · rw [fallback_exact]

private theorem fallback_max_fixed (es : List (Edge G)) (arcs : Finset (Arc n)) (f : Finset (Arc n) → α) :
    maxQueries (ofFixed (fun _ => false) (queryList es arcs f) 0) ≤ es.length := by
  induction es generalizing arcs with
  | nil => rfl
  | cons e es ih =>
    exact (Nat.add_le_add_left (max_le (ih _) (ih _)) 1).trans_eq (Nat.add_comm ..)

private theorem max_restart (p : FiniteProgram G (Option α)) (rescue : FiniteProgram G α) (k : ℕ) :
    maxQueries (restart p rescue k) ≤ k*maxQueries p + maxQueries rescue := by
  induction k with
  | zero => simp [restart]
  | succ k ih =>
    apply (bind_max p _ (k*maxQueries p + maxQueries rescue) ?_).trans_eq
    · rw [Nat.succ_mul]; ring
    · intro v; cases v with
      | none => exact ih
      | some => exact Nat.zero_le _

private theorem run_withBits_queries (h : Hidden G) (bits : ℕ → Bool) (prog : BitProgram α)
    (k : α → Program G β) (bound offset : ℕ)
    (sub : ∀ x i, (run h bits (k x) i).queries ≤ bound) :
    (run h bits (withBits prog k) offset).queries ≤ bound := by
  induction prog generalizing offset with
  | ret => exact sub _ _
  | flip g ih => exact ih _ _

private theorem compile_max (h : Hidden G) (bits : ℕ → Bool) (p : FiniteProgram G α) (rescue : Program G α)
    (K : ℕ) (rescueBound : ∀ i, (run h bits rescue i).queries ≤ K) (t i : ℕ) :
    (run h bits (compile rescue p t) i).queries ≤ maxQueries p + K := by
  induction p generalizing t i with
  | done => exact Nat.zero_le _
  | ask e k ih =>
    have z := ih (h.answer e) t i
    have choose : maxQueries (k (h.answer e)) ≤ max (maxQueries (k false)) (maxQueries (k true)) := by
      cases h.answer e <;> first | exact le_max_left .. | exact le_max_right ..
    change (run h bits (compile rescue (k (h.answer e)) t) i).queries+1 ≤ 1+max (maxQueries (k false)) (maxQueries (k true))+K
    omega
  | draw d hd g ih =>
    rw [compile]
    apply run_withBits_queries
    intro o j; cases o with
    | none => exact (rescueBound j).trans (Nat.le_add_left ..)
    | some x => exact (ih x _ _).trans (Nat.add_le_add_right (Finset.le_sup (f := fun x => maxQueries (g x)) (Finset.mem_univ x)) _)

theorem worst_queries (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (hn : 2 ≤ n) :
    (run h bits (sorter G) i).queries ≤ (budgetFactor*n*L n)*n+2*n^2 := by
  have edgeSize : G.edges.length ≤ n^2 := by
    simpa [Repair.allEdges,List.toFinset_card_of_nodup G.nodup.attach] using Partial.edge_count (Repair.allEdges G)
  have rescue (j : ℕ) : (run h bits (fallback G) j).queries ≤ n^2 := by rw [fallback_exact]; exact edgeSize
  unfold sorter; split
  next big =>
    apply (compile_max _ _ _ _ _ rescue _ _).trans
    let p := completeAttempt (Repair.allEdges G)
    let a := predictionErrorFactor*n*L n
    have cap := (attempt_max p a).trans (Nat.add_le_add (complete_attempt_cap _) (repair_cap_linear _ 3 _ hn))
    have total : maxQueries (sortAttempt p a) ≤ budgetFactor*n*L n := cap.trans_eq (by unfold budgetFactor; ring)
    have res : maxQueries (ofFixed (fun _ => false) (fallback G) 0) ≤ n^2 :=
      (fallback_max_fixed ..).trans ((List.length_attach ..).le.trans edgeSize)
    have sortMax := (max_restart (sortAttempt p a) _ n).trans (Nat.add_le_add (Nat.mul_le_mul_left n total) res)
    change maxQueries (restart (sortAttempt p a) _ n) + n^2 ≤ _
    exact (Nat.add_le_add_right sortMax _).trans_eq (by ring)
  next => exact (rescue _).trans (by omega)

private theorem eventual_power (C k : ℕ) : ∀ᶠ m : ℕ in atTop, C*m^k ≤ 2^m := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)
  have good := lim.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/((C:ℝ)+1)))
  filter_upwards [good] with m hm
  change (m:ℝ)^k / 2^m < 1/((C:ℝ)+1) at hm
  have b := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hm
  exact_mod_cast (show (C:ℝ)*m^k ≤ (2:ℝ)^m by linarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) k])

private theorem eventually_L (a : ℕ) : ∀ᶠ n : ℕ in atTop, a ≤ L n := by
  filter_upwards [eventually_ge_atTop (2^a)] with n hn
  have v := Nat.le_pow_clog (by decide : 1<2) (n+2)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hn.trans ((Nat.le_add_right n 2).trans v))

private theorem eventually_log_power (a k : ℕ) : ∀ᶠ n : ℕ in atTop, a*(L n)^k ≤ n := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (eventual_power (4*a) k)
  filter_upwards [eventually_L m,eventually_ge_atTop 2] with n h hn
  have Lpos := two_le_L hn
  have z := Nat.pow_pred_clog_lt_self (by decide : 1<2) (show 1<n+2 by omega)
  change 2^(L n-1) < n+2 at z
  have pw : 2^(L n) ≤ 2*(n+2) := by
    calc
      _ = 2^(L n-1+1) := by congr 1; omega
      _ = 2*2^(L n-1) := Nat.pow_succ' ..
      _ ≤ _ := Nat.mul_le_mul_left 2 z.le
  have bound := (hm _ h).trans pw
  nlinarith only [bound,hn]

theorem eventually_large : ∀ᶠ n : ℕ in atTop, largeInput n := by
  filter_upwards [eventually_ge_atTop 2,eventually_L (2^32),eventually_log_power blockFactor 10,
    eventually_log_power 1 3,eventually_ge_atTop tryFactor] with n h l d d3 a
  exact ⟨h,l,(show blockCut n*L n = blockFactor*(L n)^10 by unfold blockCut; ring).le.trans d,
    by simpa using d3,a⟩

/-- One public fair-bit sorter, independent of c, with exact output for
every tape and an n^(-c) query tail on every fixed promised input. -/
theorem high_probability_queries :
    (∀ (n : ℕ) (G : Graph n) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ),
      (run h bits (sorter G) i).value = h.order) ∧
    ∀ c : ℝ, 0 < c → ∃ C : ℕ, ∀ (n : ℕ) (G : Graph n) (h : Hidden G), 2 ≤ n →
      ∀ m, bitDepth (sorter G) ≤ m →
        average (fun w : Tape m Bool => if C*n*L n < (run h (tape w) (sorter G) 0).queries then (1:ℝ) else 0)
          ≤ (n:ℝ)^(-c) := by
  refine ⟨fun _ _ h bits i => sorter_exact h bits i,?_⟩
  intro c hc
  let j := ⌈c⌉₊+1
  obtain ⟨M,large⟩ := eventually_atTop.mp (eventually_large.and ((eventually_ge_atTop j).and (eventual_power 1 j)))
  let C := max (j*budgetFactor) ((budgetFactor+2)*M)
  refine ⟨C,?_⟩
  intro n G h hn m hm
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  by_cases big : M ≤ n
  · obtain ⟨active,jn,ep⟩ := large _ big
    have st : sorter G = compile (fallback G) (withFallback (completeAttempt (Repair.allEdges G))
        (predictionErrorFactor*n*L n)) (n+32) := by simp [sorter,active,ideal]
    have hfair := (fair_sorting_from_prediction h hn _ predictionErrorFactor predictionQueryFactor j jn
      (complete_attempt_cap _) (complete_attempt_accuracy h active)).2 m (st ▸ hm)
    rw [← st] at hfair
    have compare : j*(budgetFactor*n*L n) ≤ C*n*L n := by
      apply le_trans (b := j*budgetFactor*n*L n) (by simp only [Nat.mul_assoc, le_refl])
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left ..))
    have obs (w : Tape m Bool) : (if C*n*L n < (run h (tape w) (sorter G) 0).queries then (1:ℝ) else 0) ≤
        if j*(budgetFactor*n*L n) < (run h (tape w) (sorter G) 0).queries then 1 else 0 := by
      split_ifs <;> norm_num
      omega
    apply (average_mono _ _ obs).trans (hfair.trans ?_)
    have epR : (n:ℝ)^j ≤ (2:ℝ)^n := by exact_mod_cast (show n^j ≤ 2^n by simpa using ep)
    have e : 2*(1/2:ℝ)^(n+32) ≤ ((n:ℝ)^j)⁻¹ := by
      apply le_trans (b := ((2:ℝ)^n)⁻¹)
      · rw [pow_add,one_div_pow]; norm_num; field_simp; norm_num
      · exact (inv_le_inv₀ (by positivity) (by positivity)).mpr epR
    have gain : 2*((n:ℝ)^j)⁻¹ ≤ (n:ℝ)^(-c) := by
      have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
      have one : (1:ℝ) ≤ n := by linarith
      have exp : c ≤ (⌈c⌉₊:ℝ) := Nat.le_ceil _
      have ord := Real.rpow_le_rpow_of_exponent_le one exp
      rw [Real.rpow_natCast] at ord
      rw [Real.rpow_neg np.le]
      apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)^c)).mpr ?_ |>.trans_eq (one_div ..)
      rw [show j=⌈c⌉₊+1 by rfl,pow_succ]
      field_simp
      exact (mul_le_mul n2 ord (by positivity) (by positivity)).trans_eq (by ring)
    linarith only [e,gain]
  · have small (bits : ℕ → Bool) : (run h bits (sorter G) 0).queries ≤ C*n*L n := by
      apply (worst_queries h bits 0 hn).trans
      have lpos : 1 ≤ L n := (by decide : 1≤2).trans (two_le_L hn)
      calc
        _ ≤ ((budgetFactor+2)*n)*n*L n := by
          have b := Nat.mul_le_mul_left (2*n^2) lpos
          nlinarith only [b]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (Nat.le_of_not_ge big)).trans (le_max_right ..)))
    simp only [Nat.not_lt.mpr (small _),if_false,average_const]
    positivity

/-- The same algorithm retains the expected query guarantee. A worst-case
run costs at most a factor of order n more than the typical run, so the
c = 1 instance of the proved tail already suffices. -/
theorem expected_queries : ∃ K : ℕ, ∀ (n : ℕ) (G : Graph n) (h : Hidden G), 2≤n →
    ∀ m, bitDepth (sorter G) ≤ m →
      average (fun w : Tape m Bool => ((run h (tape w) (sorter G) 0).queries : ℝ)) ≤ (K*n*L n : ℕ) := by
  obtain ⟨C,tail⟩ := high_probability_queries.2 1 (by norm_num)
  refine ⟨C+budgetFactor+2,?_⟩
  intro n G h hn m hm
  let threshold := C*n*L n
  let W := (budgetFactor*n*L n)*n+2*n^2
  let q := fun w : Tape m Bool => (run h (tape w) (sorter G) 0).queries
  let indicator := fun w : Tape m Bool => if threshold < q w then (1:ℝ) else 0
  have price (w : Tape m Bool) : (q w:ℝ) ≤ threshold + (W:ℝ)*indicator w := by
    by_cases high : threshold<q w
    · have bounded : q w≤W := worst_queries h (tape w) 0 hn
      simp only [indicator,if_pos high,mul_one]
      exact (Nat.cast_le.mpr bounded).trans (le_add_of_nonneg_left (by positivity))
    · simp only [indicator,if_neg high,mul_zero,add_zero]
      exact_mod_cast Nat.le_of_not_gt high
  have bound : average indicator ≤ (n:ℝ)⁻¹ := by
    simpa only [Real.rpow_neg_one] using tail n G h hn m hm
  have mean := average_mono _ _ price
  rw [average_add,average_const,average_mul] at mean
  apply mean.trans ((add_le_add_left (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg W)) _).trans ?_)
  have np : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have scale : (1:ℝ)≤L n := by exact_mod_cast (by have := two_le_L hn; omega : 1≤L n)
  dsimp only [threshold,W]; push_cast
  field_simp
  nlinarith only [scale]

end OptimalSorting.HighProbability
