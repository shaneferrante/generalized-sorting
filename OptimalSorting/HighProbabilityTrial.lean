import OptimalSorting.HighProbabilityValidation
import OptimalSorting.IdealSorting

namespace OptimalSorting.HighProbability
open Model FiniteProgram Finset SampleCount Phases PairParameters
variable {n : ℕ} {G : Graph n} {α : Type}

/-- Stop before requesting comparison number budget + 1. -/
def limit : FiniteProgram G α → ℕ → FiniteProgram G (Option α)
  | .done x, _ => .done (some x)
  | .draw d hd k, b => .draw d hd (fun j => limit (k j) b)
  | .ask _ _, 0 => .done none
  | .ask e k, b+1 => .ask e (fun a => limit (k a) b)

def maxQueries : FiniteProgram G α → ℕ
  | .done _ => 0
  | .draw _ _ k => Finset.univ.sup (fun j => maxQueries (k j))
  | .ask _ k => 1 + max (maxQueries (k false)) (maxQueries (k true))

theorem bind_max (p : FiniteProgram G α) (next : α → FiniteProgram G β) (b : ℕ)
    (bound : ∀ x, maxQueries (next x) ≤ b) :
    maxQueries (p.bind next) ≤ maxQueries p + b := by
  induction p with
  | done x => exact (bound x).trans_eq (Nat.zero_add b).symm
  | ask e k ih =>
    simp only [FiniteProgram.bind,maxQueries]
    rw [Nat.add_assoc]
    apply Nat.add_le_add_left
    exact max_le ((ih false).trans (Nat.add_le_add_right (le_max_left ..) b))
      ((ih true).trans (Nat.add_le_add_right (le_max_right ..) b))
  | draw d hd k ih =>
    simp only [FiniteProgram.bind,maxQueries,Finset.sup_le_iff]
    exact fun i _ => (ih i).trans (Nat.add_le_add_right (Finset.le_sup (f := fun j => maxQueries (k j)) (Finset.mem_univ i)) _)

theorem map_max (p : FiniteProgram G α) (f : α → β) : maxQueries (p.map f) ≤ maxQueries p := by
  simpa only [Nat.add_zero] using bind_max p (fun x => .done (f x)) 0 (fun _ => Nat.zero_le 0)

private theorem sample_max {d : ℕ} (hd : 0 < d) (k : ℕ) :
    maxQueries ((slot (G := G) d hd).vector k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply Nat.eq_zero_of_le_zero
    rw [vector]
    apply (bind_max (slot (G := G) d hd) _ 0 (fun i => (map_max ((slot (G := G) d hd).vector k) (Fin.cons (α := fun _ : Fin (k+1) => Fin d) i)).trans ih.le)).trans
    simp only [slot,maxQueries,Nat.add_zero]
    exact Finset.sup_le (fun _ _ => Nat.zero_le 0)

private theorem tally_max {ι : Type} (entries : ι → Edge G × Bool) (test : ℕ → Bool)
    (xs : List ι) (k : ℕ) :
    maxQueries (ofFixed (fun _ => false) (Mask.tally (fun i => some (entries i)) (fun b => .done (test b)) xs k) 0) ≤ xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons i xs ih =>
    simp only [Mask.tally,ofFixed,maxQueries,List.length_cons]
    exact (Nat.add_le_add_left (max_le (ih _) (ih _)) 1).trans_eq (Nat.add_comm ..)

theorem validate_max {m : ℕ} (entries : Fin m → Edge G × Bool) (t : ℕ) :
    maxQueries (validate entries t) ≤ if t < m then maskDraws n m t else 0 := by
  unfold validate
  split
  next hm =>
    dsimp only
    apply le_trans (bind_max _ _ (maskDraws n m t) ?_)
    · rw [sample_max,Nat.zero_add]
    · intro w
      apply (map_max _ _).trans
      exact (tally_max entries _ (List.ofFn w) 0).trans_eq (List.length_ofFn ..)
  next => rfl

theorem limit_queries (p : FiniteProgram G α) (b : ℕ) : maxQueries (limit p b) ≤ b := by
  induction p generalizing b with
  | done x => exact Nat.zero_le _
  | draw d hd k ih =>
    simp only [limit,maxQueries,Finset.sup_le_iff]; exact fun j _ => ih j b
  | ask e k ih =>
    cases b with
    | zero => rfl
    | succ b =>
      simp only [limit,maxQueries]
      have := max_le (ih false b) (ih true b)
      omega

private theorem timeout_cost (h : Hidden G) (p : FiniteProgram G α) (b : ℕ) :
    mean h (limit p b) (fun o => if o.isNone then (b:ℝ)+1 else 0) ≤ cost h p := by
  induction p generalizing b with
  | done x => simp [limit,mean,cost,eval]
  | draw d hd k ih =>
    exact average_mono _ _ (fun j => ih j b)
  | ask e k ih =>
    cases b with
    | zero =>
      simp only [limit,mean,eval,cost,Option.isNone_none,ite_true,Nat.cast_zero,zero_add]
      have nonneg : 0 ≤ cost h (k (h.answer e)) := by
        induction k (h.answer e) with
        | done x => exact le_rfl
        | ask edge f ih => exact add_nonneg (by norm_num) (ih (h.answer edge))
        | draw d hd k ih =>
          letI := Fin.pos_iff_nonempty.mp hd
          exact (average_const (α := Fin d) 0).symm.le.trans (average_mono _ _ ih)
      exact le_add_of_nonneg_right nonneg
    | succ b =>
      simp only [mean,limit,eval,zero_add,cost,Nat.cast_succ]
      let q := limit (k (h.answer e)) b
      have hh := eval_mono h 0 (fun o : Option α => if o.isNone then (b:ℝ)+1+1 else 0)
        (fun o => 1+(if o.isNone then (b:ℝ)+1 else 0)) (fun o => by cases o <;> simp; linarith) q
      change _ ≤ mean h q _ at hh
      rw [mean_add,mean_const] at hh
      exact hh.trans (add_le_add_left (ih (h.answer e) b) _)

theorem limit_failure (h : Hidden G) (p : FiniteProgram G α) (b : ℕ) :
    mean h (limit p b) (fun o => if o.isNone then 1 else 0) ≤ cost h p / (b+1) := by
  apply (le_div_iff₀ (by positivity : 0 < (b:ℝ)+1)).mpr
  rw [mul_comm,← mean_scale]
  simpa only [mul_ite,mul_one,mul_zero] using timeout_cost h p b

theorem limit_success_mean (h : Hidden G) (p : FiniteProgram G α) (b : ℕ) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    mean h (limit p b) (fun o => o.elim 0 f) ≤ mean h p f := by
  induction p generalizing b with
  | done x => rfl
  | draw d hd k ih => exact average_mono _ _ (fun j => ih j b)
  | ask e k ih =>
    cases b with
    | zero => simpa [limit,mean,eval] using mean_nonneg h (k (h.answer e)) f hf
    | succ b => simpa [limit,mean,eval] using ih (h.answer e) b

def trial (p : FiniteProgram G α) (budget : ℕ) (keep : α → Bool)
    (test : α → FiniteProgram G Bool) : FiniteProgram G (Option α) :=
  (limit p budget).bind fun o => match o with
    | none => .done none
    | some x => if keep x then (test x).map (fun ok => if ok then some x else none) else .done none

theorem trial_false_accept (h : Hidden G) (p : FiniteProgram G α) (budget : ℕ)
    (keep : α → Bool) (test : α → FiniteProgram G Bool) (err : α → Prop) [DecidablePred err]
    (δ : ℝ) (hδ : 0 ≤ δ) (sound : ∀ x, keep x → err x →
      mean h (test x) (fun a => if a then 1 else 0) ≤ δ) :
    mean h (trial p budget keep test) (fun o => o.elim 0 (fun x => if err x then 1 else 0)) ≤ δ := by
  unfold trial
  rw [mean_bind,← mean_const h (limit p budget) δ]
  apply eval_mono
  intro o
  cases o with
  | none => exact hδ
  | some x =>
    by_cases k : keep x
    · simp only [k,if_true,mean_map]
      by_cases he : err x
      · have eq (a : Bool) : (if a then some x else none).elim (0:ℝ) (fun x => if err x then 1 else 0) =
            (if a then 1 else 0) := by cases a <;> simp [he]
        simp_rw [eq]; exact sound x k he
      · have eq (a : Bool) : (if a then some x else none).elim (0:ℝ) (fun x => if err x then 1 else 0) = 0 := by
          cases a <;> simp [he]
        simp_rw [eq]; rw [mean_const]; exact hδ
    · simp [k,mean,eval,hδ]

/-- Rejection costs include timeouts, public volume checks, large prospective
error, and statistical rejection of an accurate candidate. -/
theorem trial_failure (h : Hidden G) (p : FiniteProgram G α) (budget : ℕ)
    (keep : α → Bool) (test : α → FiniteProgram G Bool) (accurate : α → Prop) [DecidablePred accurate]
    (δ : ℝ) (hδ : 0 ≤ δ) (complete : ∀ x, keep x → accurate x →
      mean h (test x) (fun a => if a then 0 else 1) ≤ δ) :
    mean h (trial p budget keep test) (fun x => if x.isNone then 1 else 0) ≤
      cost h p / (budget+1) + mean h p (fun x => if keep x ∧ accurate x then 0 else 1) + δ := by
  let bad := fun x : α => if keep x ∧ accurate x then (0:ℝ) else 1
  unfold trial
  rw [mean_bind]
  have hb (x : α) : 0 ≤ bad x := by dsimp [bad]; split <;> norm_num
  apply le_trans (b := mean h (limit p budget) (fun o => (if o.isNone then 1 else 0) + o.elim 0 bad + δ))
  · apply eval_mono
    intro o
    cases o with
    | none => simp [mean,eval,hδ]
    | some x =>
      by_cases k : keep x
      · simp only [k,if_true,mean_map,Option.isNone_some,Option.elim_some]
        have eq (a : Bool) : (if (if a then some x else none).isNone then (1:ℝ) else 0) = if a then 0 else 1 := by cases a <;> rfl
        simp_rw [eq]
        by_cases hx : accurate x
        · simpa [bad,k,hx] using complete x k hx
        · have one : mean h (test x) (fun a => if a then 0 else 1) ≤ 1 := by
            apply le_trans (b := mean h (test x) (fun _ => (1:ℝ))) _ (mean_const ..).le
            apply eval_mono; intro a; cases a <;> norm_num
          simpa [bad,k,hx] using one.trans (show (1:ℝ) ≤ 1+δ by linarith)
      · simp [k,bad,mean,eval,hδ]
  · rw [mean_add,mean_add,mean_const]
    exact add_le_add_right (add_le_add (limit_failure ..) (limit_success_mean h p budget bad hb)) δ

end OptimalSorting.HighProbability
