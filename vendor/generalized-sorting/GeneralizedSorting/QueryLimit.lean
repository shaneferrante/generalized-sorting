import GeneralizedSorting.QueryProgram

/-! An actual query cap, and the exact trace-law relation needed to turn a
high-probability query bound into an all-branch cap with explicit failure.
-/

namespace GeneralizedSorting

def QueryProgram.limit {N : ℕ} {G : Input N} {α : Type*} :
    QueryProgram G α → ℕ → QueryProgram G (Option α)
  | .ret a, _ => .ret (some a)
  | .flip branch, B => .flip (fun b => (branch b).limit B)
  | .ask _ _, 0 => .ret none
  | .ask q branch, B + 1 => .ask q (fun b => (branch b).limit B)

noncomputable def QueryProgram.costLaw {N : ℕ} {G : Input N} {α : Type*}
    (oracle : Query G → Bool) : QueryProgram G α → PMF (α × ℕ)
  | .ret a => PMF.pure (a, 0)
  | .flip branch => (PMF.uniformOfFintype (Fin 2)).bind (fun b => (branch b).costLaw oracle)
  | .ask q branch => ((branch (oracle q)).costLaw oracle).map (fun out => (out.1, out.2 + 1))

def cappedOutput {α : Type*} (B : ℕ) (out : α × ℕ) : Option α :=
  if out.2 ≤ B then some out.1 else none

theorem QueryProgram.limit_queries {N : ℕ} {G : Input N} {α : Type*}
    (p : QueryProgram G α) (B : ℕ) : (p.limit B).queryCount ≤ B := by
  induction p generalizing B with
  | ret a => exact Nat.zero_le _
  | flip branch ih => exact max_le (ih 0 B) (ih 1 B)
  | ask q branch ih =>
    cases B with
    | zero => exact le_rfl
    | succ B =>
      have hf := ih false B
      have ht := ih true B
      change 1 + max ((branch false).limit B).queryCount ((branch true).limit B).queryCount ≤ B + 1
      omega

theorem QueryProgram.limit_bits {N : ℕ} {G : Input N} {α : Type*}
    (p : QueryProgram G α) (B : ℕ) : (p.limit B).bitCount ≤ p.bitCount := by
  induction p generalizing B with
  | ret a => exact le_rfl
  | flip branch ih =>
    exact Nat.add_le_add_left (max_le_max (ih 0 B) (ih 1 B)) 1
  | ask q branch ih =>
    cases B with
    | zero => exact Nat.zero_le _
    | succ B => exact max_le_max (ih false B) (ih true B)

theorem QueryProgram.costLaw_value {N : ℕ} {G : Input N} {α : Type*}
    (p : QueryProgram G α) (oracle : Query G → Bool) :
    (p.costLaw oracle).map Prod.fst = p.law oracle := by
  induction p with
  | ret a => simp [costLaw, law, PMF.pure_map]
  | flip branch ih =>
    simp only [costLaw, law, PMF.map_bind, ih]
  | ask q branch ih =>
    simpa only [costLaw, PMF.map_comp, Function.comp_def, law] using ih (oracle q)

theorem QueryProgram.limit_law {N : ℕ} {G : Input N} {α : Type*}
    (p : QueryProgram G α) (oracle : Query G → Bool) (B : ℕ) :
    (p.limit B).law oracle = (p.costLaw oracle).map (cappedOutput B) := by
  induction p generalizing B with
  | ret a => simp [limit, law, costLaw, PMF.pure_map, cappedOutput]
  | flip branch ih =>
    simp only [limit, law, costLaw, PMF.map_bind]
    congr 1
    funext b
    exact ih b B
  | ask q branch ih =>
    cases B with
    | zero =>
      simp only [limit, law, costLaw, PMF.map_comp, Function.comp_def]
      have he : (fun out : α × ℕ => cappedOutput 0 (out.1, out.2 + 1)) = Function.const _ none := by
        funext out; simp [cappedOutput]
      rw [he, PMF.map_const]
    | succ B =>
      simp only [limit, law, costLaw, PMF.map_comp, Function.comp_def]
      have he : (fun out : α × ℕ => cappedOutput (B + 1) (out.1, out.2 + 1)) = cappedOutput B := by
        funext out; simp [cappedOutput]
      rw [he]
      exact ih (oracle q) B

theorem QueryProgram.limit_support {N : ℕ} {G : Input N} {α : Type*}
    (p : QueryProgram G α) (oracle : Query G → Bool) (B : ℕ) (a : α)
    (ha : some a ∈ ((p.limit B).law oracle).support) : a ∈ (p.law oracle).support := by
  rw [limit_law] at ha
  obtain ⟨out, ho, he⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  have hv : out.1 = a := by
    unfold cappedOutput at he
    split at he
    · exact Option.some.inj he
    · simp at he
  rw [← costLaw_value]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨out, ho, hv⟩

end GeneralizedSorting
