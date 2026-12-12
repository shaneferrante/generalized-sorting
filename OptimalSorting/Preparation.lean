import OptimalSorting.PartialTheorem
import OptimalSorting.Support

namespace OptimalSorting.Preparation
open Finset Model FiniteProgram Partial Phases Real
variable {n : ℕ} {G : Graph n}

/-- Replace the provisional prediction only on the previous pending set. -/
def merge (old new : Prediction G) : Prediction G :=
  ⟨new.pending ∩ old.pending,fun e => if e ∈ old.pending then new.direction e else old.direction e⟩

def step (cut : ℕ) (p : Prediction G) : FiniteProgram G (Prediction G) :=
  if cut ≤ p.pending.card ⌈/⌉ n then (predictor p.pending coarseDenominator).map (merge p) else .done p

def prepare (F : Finset (Edge G)) (cut : ℕ) : ℕ → FiniteProgram G (Prediction G)
  | 0 => .done ⟨F,fun _ => false⟩
  | j+1 => (prepare F cut j).bind (step cut)

theorem pending_subset (F : Finset (Edge G)) (cut j : ℕ) :
    Ensures (fun p => p.pending ⊆ F) (prepare F cut j) := by
  induction j with
  | zero => exact Subset.refl _
  | succ j ih =>
    apply (ensures_bind ..).mpr
    apply ensures_mono _ ih
    intro p hp; unfold step; split
    · apply (ensures_bind ..).mpr
      apply ensures_of_all
      exact fun x => inter_subset_right.trans hp
    · exact hp

theorem merge_errors (h : Hidden G) (F : Finset (Edge G)) (p q : Prediction G) (hp : p.pending ⊆ F) :
    mistakes h F (merge p q) = mistakes h F p + mistakes h p.pending q := by
  let old := (F \ p.pending).filter fun e => h.answer e ≠ p.direction e
  let fresh := (p.pending \ q.pending).filter fun e => h.answer e ≠ q.direction e
  have hd : Disjoint old fresh := disjoint_left.mpr (fun e he hm =>
    (mem_sdiff.mp (mem_filter.mp he).1).2 (mem_sdiff.mp (mem_filter.mp hm).1).1)
  have he : (F \ (merge p q).pending).filter (fun e => h.answer e ≠ (merge p q).direction e) = old ∪ fresh := by
    ext e
    by_cases hh : e ∈ p.pending
    · simp [merge,old,fresh,hh,hp hh]
    · simp [merge,old,fresh,hh]
  exact (congrArg card he).trans (card_union_of_disjoint hd)

/-- Expected held size during preparation, with low-density calls stopped. -/
theorem prepare_pending (h : Hidden G) (F : Finset (Edge G)) (cut k : ℕ)
    (hn : 2 ≤ n) (hcut : 2^32*L n ≤ cut) :
    mean h (prepare F cut k) (fun p => (p.pending.card:ℝ)) ≤ F.card/(4:ℝ)^k + 4*(n:ℝ)*cut/3 := by
  let size := fun p : Prediction G => (p.pending.card:ℝ)
  let f := fun j => mean h (prepare F cut j) size
  have hnext (j : ℕ) : f (j+1) ≤ f j/4 + (n:ℝ)*cut := by
    have hlocal (p : Prediction G) : mean h (step cut p) size ≤ (1/4:ℝ)*size p + (n:ℝ)*cut := by
      unfold step; split
      next active =>
        rw [mean_map]
        have hh := (partial_predictor h p.pending hn (hcut.trans active)).deferred_quarter
        apply (eval_mono h 0 _ size (fun q => by change ((q.pending ∩ p.pending).card:ℝ) ≤ q.pending.card; exact_mod_cast (card_le_card (inter_subset_left : q.pending ∩ p.pending ⊆ q.pending))) _).trans
        exact hh.trans (by dsimp [size]; linarith [show 0 ≤ (n:ℝ)*cut by positivity])
      next stopped =>
        have hu := (density_bounds p.pending (by omega : 0 < n)).1
        have hs := hu.trans (Nat.mul_le_mul_left n (Nat.le_of_lt (lt_of_not_ge stopped)))
        change (p.pending.card:ℝ) ≤ (1/4:ℝ)*p.pending.card + n*cut
        exact (show (p.pending.card:ℝ) ≤ n*cut by exact_mod_cast hs).trans (le_add_of_nonneg_left (by positivity))
    have hh := eval_mono h 0 _ _ hlocal (prepare F cut j)
    change mean h _ _ ≤ mean h _ _ at hh
    rw [mean_add,mean_scale,mean_const] at hh
    change mean h ((prepare F cut j).bind (step cut)) size ≤ _
    rw [mean_bind]; exact hh.trans_eq (by dsimp [f]; ring)
  have hh := stopped_iterate f k (by norm_num : (1:ℝ) < 4) (by positivity : 0 ≤ (n:ℝ)*cut) (fun j _ => hnext j)
  exact hh.trans_eq (by change (F.card:ℝ)/4^k + 4*((n:ℝ)*cut)/(4-1) = _; ring)

/-- For a fixed incoming domain, each active call has density between the cut
and the original density. Costs and mistakes therefore add once per scheduled call. -/
theorem prepare_cost_errors (h : Hidden G) (F : Finset (Edge G)) (cut k : ℕ)
    (hn : 2 ≤ n) (hcut : 2^32*L n ≤ cut) (hlog : (L n)^2 ≤ cut) :
    let D := F.card ⌈/⌉ n
    cost h (prepare F cut k) ≤ k*(2*queryConstant*(n:ℝ)) ∧
      mean h (prepare F cut k) (fun p => (mistakes h F p:ℝ)) ≤ k*(stageErrorConstant*n*(D:ℝ)^(1/7:ℝ)) := by
  let D := F.card ⌈/⌉ n
  let Q := 2*queryConstant*(n:ℝ)
  let E := stageErrorConstant*n*(D:ℝ)^(1/7:ℝ)
  let err := fun p : Prediction G => (mistakes h F p:ℝ)
  have hc (p : Prediction G) (hp : p.pending ⊆ F) : cost h (step cut p) ≤ Q ∧
      mean h (step cut p) err ≤ err p+E := by
    unfold step; split
    next active =>
      let d := p.pending.card ⌈/⌉ n
      have hh := partial_predictor h p.pending hn (hcut.trans active)
      have hd : d ≤ D := (ceilDiv_le_iff_le_mul (by omega : 0 < n)).mpr ((card_le_card hp).trans (density_bounds F (by omega)).1)
      have hl : (L n:ℝ)^2 ≤ d := by exact_mod_cast hlog.trans active
      have hl' : (L n:ℝ) ≤ sqrt d := (Real.le_sqrt (by positivity) (by positivity)).mpr hl
      have hpos : 0 < d := by have := two_le_L hn; omega
      have hdiv : (L n:ℝ)/sqrt d ≤ 1 := (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr hl'
      constructor
      · rw [cost_map]; apply hh.queries.trans
        change queryConstant*n*(1+(L n:ℝ)/sqrt d) ≤ Q
        dsimp [Q]; nlinarith only [mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (queryConstant:ℝ)*n)]
      · rw [mean_map]
        have he (q : Prediction G) : err (merge p q) = err p + (mistakes h p.pending q:ℝ) := by
          dsimp only [err]; rw [merge_errors h F p q hp,Nat.cast_add]
        simp_rw [he]; rw [mean_add,mean_const]
        apply add_le_add_left
        apply hh.committed_errors.trans; dsimp only [E,d,D]; gcongr
    next =>
      constructor
      · change (0:ℝ) ≤ Q; dsimp [Q]; positivity
      · exact le_add_of_nonneg_right (by dsimp [E]; positivity)
  change cost h _ ≤ k*Q ∧ mean h _ err ≤ k*E
  induction k with
  | zero =>
    constructor
    · simp [prepare,cost,eval]
    · simp [prepare,mean,eval,err,mistakes]
  | succ k ih =>
    let p := prepare F cut k
    have hq := eval_mono_on h 0 _ (fun _ => Q) p (ensures_mono p (pending_subset F cut k) (fun v hv => (hc v hv).1))
    change mean h p _ ≤ mean h p _ at hq; rw [mean_const] at hq
    have he := eval_mono_on h 0 _ _ p (ensures_mono p (pending_subset F cut k) (fun v hv => (hc v hv).2))
    change mean h p _ ≤ mean h p _ at he; rw [mean_add,mean_const] at he
    rw [prepare,cost_bind,mean_bind]; push_cast
    change cost h p ≤ _ ∧ mean h p err ≤ _ at ih
    constructor <;> linarith only [ih.1,ih.2,he,hq]

end OptimalSorting.Preparation
