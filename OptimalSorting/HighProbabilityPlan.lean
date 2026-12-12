import OptimalSorting.HighProbabilityAttempts
import OptimalSorting.HighProbabilityRestart
import OptimalSorting.ColumnDraw

/-! A retrying comparison program. A rejected local call preserves its public
continuation. A successful call selects the next continuation from its actual
output. The entire execution shares one global attempt budget. -/
namespace OptimalSorting.HighProbability
open Model FiniteProgram Phases
variable {n : ℕ} {G : Graph n} {σ α β : Type}

inductive RetryPlan (G : Graph n) (σ α : Type)
  | done (out : α)
  | call (attempt : FiniteProgram G (Option σ)) (next : σ → RetryPlan G σ α)

namespace RetryPlan

def bind (p : RetryPlan G σ α) (f : α → RetryPlan G σ β) : RetryPlan G σ β :=
  match p with
  | .done a => f a
  | .call a k => .call a fun v => (k v).bind f

/-- A cap on each call, including every possible continuation of every return. -/
def Capped (b : ℕ) : RetryPlan G σ α → Prop
  | .done _ => True
  | .call a k => maxQueries a ≤ b ∧ ∀ x, Capped b (k x)

theorem capped_bind (p : RetryPlan G σ α) (f : α → RetryPlan G σ β) (b : ℕ)
    (hp : Capped b p) (hf : ∀ x, Capped b (f x)) : Capped b (p.bind f) := by
  induction p with
  | done x => exact hf x
  | call a k ih => exact ⟨hp.1,fun x => ih x (hp.2 x)⟩

/-- At most k accepted calls remain. A local rejection has probability at most
one half and an acceptance outside its proof invariant has probability at most δ. -/
inductive Valid (h : Hidden G) (δ : ℝ) (post : α → Prop) :
    ℕ → RetryPlan G σ α → Prop
  | done (k : ℕ) (x : α) (ok : post x) : Valid h δ post k (.done x)
  | call (k : ℕ) (a : FiniteProgram G (Option σ)) (f : σ → RetryPlan G σ α)
      (safe : σ → Prop) [DecidablePred safe]
      (leak : mean h a (fun o => o.elim 0 fun v => if safe v then 0 else 1) ≤ δ)
      (reject : mean h a (fun o => if o.isNone then 1 else 0) ≤ 1/2)
      (child : ∀ v, safe v → Valid h δ post k (f v)) :
      Valid h δ post (k+1) (.call a f)

theorem valid_weaken {h : Hidden G} {δ : ℝ} {P : α → Prop}
    {p : RetryPlan G σ α} {k : ℕ} (hp : Valid h δ P k p) (j : ℕ) : Valid h δ P (k+j) p := by
  induction hp with
  | done k x ok => exact .done _ _ ok
  | call k a f safe leak reject child ih =>
    rw [Nat.succ_add]
    exact .call _ _ _ safe leak reject ih

theorem valid_mono {h : Hidden G} {δ : ℝ} {P Q : α → Prop} {p : RetryPlan G σ α} {k : ℕ}
    (hp : Valid h δ P k p) (imp : ∀ z, P z → Q z) : Valid h δ Q k p := by
  induction hp with
  | done j x hx => exact .done _ _ (imp x hx)
  | call j a f good leak rej child ih => exact .call _ _ _ good leak rej ih

theorem valid_bind {h : Hidden G} {δ : ℝ} {P : α → Prop} {Q : β → Prop}
    {p : RetryPlan G σ α} {k : ℕ} (hp : Valid h δ P k p) (f : α → RetryPlan G σ β) (m : ℕ)
    (hf : ∀ x, P x → Valid h δ Q m (f x)) : Valid h δ Q (k+m) (p.bind f) := by
  induction hp with
  | done k x ok =>
    rw [Nat.add_comm]
    exact valid_weaken (hf x ok) _
  | call k a g safe leak reject child ih =>
    rw [Nat.succ_add]
    exact .call _ _ _ safe leak reject ih

abbrev State (G : Graph n) (σ α : Type) := ℕ × RetryPlan G σ α

def tick : State G σ α → FiniteProgram G (State G σ α)
  | (k,.done x) => .done (k,.done x)
  | (k,.call a f) => a.map fun o => o.elim (k,.call a f) (fun x => (k-1,f x))

def remaining : State G σ α → ℕ
  | (_, .done _) => 0
  | (k, .call _ _) => k

private theorem remaining_le (k : ℕ) (p : RetryPlan G σ α) : remaining (k,p) ≤ k := by
  cases p <;> simp [remaining]

def result : State G σ α → Option α
  | (_, .done x) => some x
  | (_, .call _ _) => none

def execute (p : RetryPlan G σ α) (required attempts : ℕ) : FiniteProgram G (Option α) :=
  (advance tick attempts (required,p)).map result

theorem execute_cap (p : RetryPlan G σ α) (required attempts budget : ℕ) (cap : Capped budget p) :
    maxQueries (execute p required attempts) ≤ attempts*budget := by
  apply (map_max _ _).trans
  have bound (s : State G σ α) (t : ℕ) (hs : Capped budget s.2) :
      maxQueries (advance tick t s) ≤ t*budget := by
    induction t generalizing s with
    | zero => simp [advance,maxQueries]
    | succ t ih =>
      obtain ⟨k,p⟩ := s
      cases p with
      | done x => exact (ih (k,.done x) trivial).trans ((Nat.le_add_right (t*budget) budget).trans_eq (Nat.succ_mul ..).symm)
      | call a f =>
        change maxQueries (((a.map _).bind _)) ≤ _
        rw [map,ColumnDraw.bind_assoc]
        apply (bind_max a _ (t*budget) ?_).trans ((Nat.add_le_add_right hs.1 _).trans_eq
          ((Nat.add_comm ..).trans (Nat.succ_mul ..).symm))
        intro o; cases o with
        | none => exact ih (k,.call a f) hs
        | some x => exact ih (k-1,f x) (hs.2 x)
  exact bound _ _ cap

theorem execute_risk (h : Hidden G) (δ : ℝ) (hδ : 0 ≤ δ) (P : α → Prop) [DecidablePred P]
    (p : RetryPlan G σ α) (k T : ℕ) (valid : Valid h δ P k p) :
    mean h (execute p k T) (fun o => o.elim 1 fun x => if P x then 0 else 1) ≤
      T*δ+(3/4:ℝ)^T*2^k := by
  classical
  let safe (s : State G σ α) := Valid h δ P s.1 s.2
  have leak (s : State G σ α) (hs : safe s) :
      mean h (tick s) (fun u => if safe u then 0 else 1) ≤ δ := by
    obtain ⟨j,p⟩ := s
    cases hs with
    | done j x hx => simpa [tick,mean,eval,safe,Valid.done j x hx] using hδ
    | call j a f good risk reject child =>
      rw [tick,mean_map]
      apply le_trans _ risk
      apply eval_mono
      intro o
      cases o with
      | none =>
        have current : safe (j+1,.call a f) := Valid.call j a f good risk reject child
        simp [current]
      | some x =>
        by_cases ok : good x
        · have next : safe (j,f x) := child x ok
          simp [ok,next]
        · simp [ok]; split <;> norm_num
  have mono (s : State G σ α) (_ : safe s) :
      Ensures (fun u => safe u → remaining u ≤ remaining s) (tick s) := by
    obtain ⟨j,p⟩ := s
    cases p with
    | done => exact fun _ => le_rfl
    | call a f =>
      apply (ensures_bind ..).mpr
      apply ensures_of_all
      intro o _
      cases o with
      | none => exact le_rfl
      | some x =>
        exact (remaining_le (j-1) (f x)).trans (Nat.sub_le ..)
  have retry (s : State G σ α) (hs : safe s) (hr : 0 < remaining s) :
      mean h (tick s) (fun u => if safe u ∧ remaining u = remaining s then 1 else 0) ≤ 1/2 := by
    obtain ⟨j,p⟩ := s
    cases hs with
    | done j x hx => exact (Nat.lt_irrefl 0 hr).elim
    | call j a f good risk reject child =>
      rw [tick,mean_map]
      apply le_trans _ reject
      apply eval_mono
      intro o
      cases o with
      | none => simp only [Option.elim_none,Option.isNone_none,if_true]; split <;> norm_num
      | some x =>
        have ne : remaining (j,f x) ≠ j+1 := by have := remaining_le j (f x); omega
        change (if safe (j,f x) ∧ remaining (j,f x) = j+1 then (1:ℝ) else 0) ≤ 0
        simp [ne]
  have b := adaptive_attempts h tick safe remaining δ hδ leak mono retry T (k,p) valid
  rw [execute,mean_map]
  apply le_trans (b := mean h (advance tick T (k,p)) (fun u => if safe u ∧ remaining u = 0 then 0 else 1))
  · apply eval_mono
    rintro ⟨j,z⟩
    split_ifs with ok
    · obtain ⟨hv,hz⟩ := ok
      cases hv with
      | done j x hx => simp [result,hx]
      | call => simp [remaining] at hz
    · cases z <;> simp [result]; split <;> norm_num
  · apply b.trans
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    cases p <;> simp [remaining]; split <;> first | positivity | rfl

end RetryPlan
end OptimalSorting.HighProbability
