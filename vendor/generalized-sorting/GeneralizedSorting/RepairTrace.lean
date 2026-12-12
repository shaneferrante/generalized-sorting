import GeneralizedSorting.RepairRecordConfidence
import GeneralizedSorting.RepairErrorMass

/-! One finite joint trace contains actual query counts and all vertex marks.
The trace is an analysis law, not an extra input or randomized oracle. -/

namespace GeneralizedSorting
open Finset
open scoped BigOperators

abbrev RepairTraceValue (N fuel : ℕ) :=
  Option (RepairState N) × (Fin N → Fin (fuel + 1)) × Fin (2 * fuel + 1)

def repairOptionMark {N : ℕ} (s t : Option (RepairState N)) (u : Fin N) : Bool :=
  match s, t with
  | some s, some t => repairMark s t u
  | _, _ => false

noncomputable def repairCostKernel {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) : Option (RepairState N) → PMF (Option (RepairState N) × Fin 3)
  | none => PMF.pure (none, 0)
  | some s => if s.processed = univ then PMF.pure (some s, 0)
    else (repairStep P trials s).boundedCostLaw (fun q => q.answer h) 2

def repairTraceCons {N fuel : ℕ} (s : Option (RepairState N))
    (first : Option (RepairState N) × Fin 3) (last : RepairTraceValue N fuel) : RepairTraceValue N (fuel + 1) :=
  (last.1, (fun u => markCount (repairOptionMark s first.1 u) (last.2.1 u)),
    ⟨first.2.val + last.2.2.val, by have h1 := first.2.isLt; have h2 := last.2.2.isLt; omega⟩)

noncomputable def repairTraceLaw {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) : (fuel : ℕ) → Option (RepairState N) → PMF (RepairTraceValue N fuel)
  | 0, s => PMF.pure (s, fun _ => 0, 0)
  | fuel + 1, s => (repairCostKernel P h trials s).bind (fun first =>
      (repairTraceLaw P h trials fuel first.1).map (repairTraceCons s first))

theorem repairCostKernel_mark {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (u : Fin N) (s : Option (RepairState N)) :
    (repairCostKernel P h trials s).map (fun out => (out.1, repairOptionMark s out.1 u)) =
      repairMarkedKernel P h trials u s := by
  cases s with
  | none => simp [repairCostKernel, repairMarkedKernel, PMF.pure_map, repairOptionMark]
  | some s =>
    by_cases ha : s.processed = univ
    · simp [repairCostKernel, repairMarkedKernel, ha, PMF.pure_map, repairOptionMark, repairMark]
    · simp only [repairCostKernel, repairMarkedKernel, if_neg ha]
      have he : (fun out : Option (RepairState N) × Fin 3 =>
          (out.1, repairOptionMark (some s) out.1 u)) =
          (fun out : Option (RepairState N) => (out, out.elim false (fun t => repairMark s t u))) ∘ Prod.fst := by
        funext out
        rcases out with ⟨out, q⟩
        cases out <;> rfl
      rw [he, ← PMF.map_comp, QueryProgram.boundedCostLaw_value]

theorem repairTrace_mark_law {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel : ℕ) (u : Fin N) (s : Option (RepairState N)) :
    (repairTraceLaw P h trials fuel s).map (fun out => (out.1, out.2.1 u)) =
      markedWalk (repairMarkedKernel P h trials u) fuel s := by
  induction fuel generalizing s with
  | zero => simp [repairTraceLaw, markedWalk, PMF.pure_map]
  | succ fuel ih =>
    rw [repairTraceLaw, PMF.map_bind, markedWalk, ← repairCostKernel_mark, PMF.bind_map]
    congr 1
    funext first
    rw [PMF.map_comp]
    have he : (fun out : RepairTraceValue N fuel =>
        ((repairTraceCons s first out).1, (repairTraceCons s first out).2.1 u)) =
        (fun out : Option (RepairState N) × Fin (fuel + 1) =>
          (out.1, markCount (repairOptionMark s first.1 u) out.2)) ∘ (fun out => (out.1, out.2.1 u)) := rfl
    change (repairTraceLaw P h trials fuel first.1).map
      (fun out => ((repairTraceCons s first out).1, (repairTraceCons s first out).2.1 u)) = _
    rw [he, ← PMF.map_comp, ih]
    rfl

theorem repairTrace_none {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel : ℕ) :
    repairTraceLaw P h trials fuel none = PMF.pure (none, fun _ => 0, 0) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simp [repairTraceLaw, repairCostKernel, ih, PMF.pure_map, repairTraceCons, repairOptionMark, markCount]

theorem repairTrace_finished {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel : ℕ) (s : RepairState N) (ha : s.processed = univ) :
    repairTraceLaw P h trials fuel (some s) = PMF.pure (some s, fun _ => 0, 0) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simp [repairTraceLaw, repairCostKernel, ha, ih, PMF.pure_map, repairTraceCons,
      repairOptionMark, repairMark, markCount]

end GeneralizedSorting
