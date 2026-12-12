import OptimalSorting.DenseTheorem

namespace OptimalSorting.Schedule
open Model Finset FiniteProgram Partial Preparation Phases
variable {n : ℕ} {G : Graph n}

abbrev Predictor (G : Graph n) := Finset (Edge G) → FiniteProgram G (Prediction G)

def advance (predict : Predictor G) (cut : ℕ) (p : Prediction G) : FiniteProgram G (Prediction G) :=
  if cut ≤ p.pending.card ⌈/⌉ n then (predict p.pending).map (merge p) else .done p

def rounds (predict : Predictor G) (cut : ℕ) (F : Finset (Edge G)) : ℕ → FiniteProgram G (Prediction G)
  | 0 => .done ⟨F,fun _ => false⟩
  | j+1 => (rounds predict cut F j).bind (advance predict cut)

theorem rounds_subset (predict : Predictor G) (cut : ℕ) (F : Finset (Edge G)) (j : ℕ) :
    Ensures (fun p => p.pending ⊆ F) (rounds predict cut F j) := by
  induction j with
  | zero => exact Subset.refl _
  | succ j ih =>
    apply (ensures_bind ..).mpr
    apply ensures_mono _ ih
    intro p hp; unfold advance; split
    · apply (ensures_bind ..).mpr
      exact ensures_of_all _ (fun _ => inter_subset_right.trans hp)
    · exact hp

structure Contract (h : Hidden G) (predict : Predictor G) (cut : ℕ) (F : Finset (Edge G))
    (q queries errors : ℝ) : Prop where
  shrink : 1 < q
  query_nonneg : 0 ≤ queries
  error_nonneg : 0 ≤ errors
  onActive : ∀ U ⊆ F, cut ≤ U.card ⌈/⌉ n →
    mean h (predict U) (fun z => (z.pending.card:ℝ)) ≤ U.card/q ∧
    cost h (predict U) ≤ queries ∧ mean h (predict U) (fun z => (mistakes h U z:ℝ)) ≤ errors

/-- The stopped recurrence uses the expectation at the start of each round.
A skipped round preserves every commitment and costs zero comparisons. -/
theorem round_bounds (h : Hidden G) (hn : 0 < n) (predict : Predictor G) (cut : ℕ) (F : Finset (Edge G))
    (q queries errors : ℝ) (spec : Contract h predict cut F q queries errors) (k : ℕ) :
    let p := rounds predict cut F k
    mean h p (fun z => (z.pending.card:ℝ)) ≤ F.card/q^k + q*(n*cut)/(q-1) ∧
    cost h p ≤ k*queries ∧ mean h p (fun z => (mistakes h F z:ℝ)) ≤ k*errors := by
  let P := rounds predict cut F
  let size := fun z : Prediction G => (z.pending.card:ℝ)
  let err := fun z => (mistakes h F z:ℝ)
  let next := advance predict cut
  have hq : 0 < q := by linarith [spec.shrink]
  have hstep (z : Prediction G) (hz : z.pending ⊆ F) :
      mean h (next z) size ≤ (1/q)*size z + n*cut ∧ cost h (next z) ≤ queries ∧
      mean h (next z) err ≤ err z + errors := by
    dsimp only [next,advance]; split
    next active =>
      obtain ⟨hs,hc,he⟩ := spec.onActive _ hz active
      rw [mean_map,cost_map,mean_map]
      have hclip (y : Prediction G) : size (merge z y) ≤ size y := by
        change ((y.pending ∩ z.pending).card:ℝ) ≤ y.pending.card
        exact_mod_cast card_le_card (inter_subset_left : y.pending ∩ z.pending ⊆ y.pending)
      refine ⟨(eval_mono h 0 _ _ hclip _).trans (hs.trans ?_),hc,?_⟩
      · rw [one_div_mul_eq_div]; exact le_add_of_nonneg_right (by positivity)
      · have hpart (y : Prediction G) : err (merge z y) = err z + (mistakes h z.pending y:ℝ) := by
          dsimp only [err]; rw [merge_errors h F z y hz,Nat.cast_add]
        simp_rw [hpart]; rw [mean_add,mean_const]
        exact add_le_add_left he _
    next stopped =>
      have hs := (density_bounds z.pending hn).1.trans (Nat.mul_le_mul_left n (le_of_lt (lt_of_not_ge stopped)))
      refine ⟨?_,spec.query_nonneg,le_add_of_nonneg_right spec.error_nonneg⟩
      change (z.pending.card:ℝ) ≤ (1/q)*z.pending.card+n*cut
      exact (show (z.pending.card:ℝ) ≤ n*cut by exact_mod_cast hs).trans (le_add_of_nonneg_left (by positivity))
  let f := fun j => mean h (P j) size
  have hp (j : ℕ) := rounds_subset predict cut F j
  have hs (j : ℕ) : f (j+1) ≤ f j/q + n*cut := by
    change mean h ((P j).bind next) size ≤ _
    rw [mean_bind]
    have ht := eval_mono_on h 0 _ _ (P j) (ensures_mono _ (hp j) (fun z hz => (hstep z hz).1))
    change _ ≤ mean h (P j) _ at ht
    rw [mean_add,mean_scale,mean_const,one_div_mul_eq_div] at ht
    exact ht
  refine ⟨stopped_iterate f k spec.shrink (by positivity) (fun j _ => hs j),?_⟩
  change cost h (P k) ≤ k*queries ∧ mean h (P k) err ≤ k*errors
  induction k with
  | zero =>
    constructor
    · change (0:ℝ) ≤ (0:ℕ)*queries; simp
    · change (((F \ F).filter _).card:ℝ) ≤ (0:ℕ)*errors; simp
  | succ j ih =>
    change cost h ((P j).bind next) ≤ _ ∧ mean h ((P j).bind next) err ≤ _
    rw [cost_bind,mean_bind]
    have hc := eval_mono_on h 0 _ _ (P j) (ensures_mono _ (hp j) (fun z hz => (hstep z hz).2.1))
    have he := eval_mono_on h 0 _ _ (P j) (ensures_mono _ (hp j) (fun z hz => (hstep z hz).2.2))
    change mean h (P j) _ ≤ mean h (P j) _ at hc he
    rw [mean_const] at hc
    rw [mean_add,mean_const] at he
    constructor <;> push_cast <;> linarith only [hc,he,ih.1,ih.2]

end OptimalSorting.Schedule
