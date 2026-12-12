import GeneralizedSorting.RepairMarkedKernel

namespace GeneralizedSorting
open Finset

theorem markedWalk_state_law {α : Type*} (K : α → PMF (α × Bool)) (fuel : ℕ) (s : α) :
    (markedWalk K fuel s).map Prod.fst = kernelWalk (fun x => (K x).map Prod.fst) fuel s := by
  induction fuel generalizing s with
  | zero => simp [markedWalk, kernelWalk, PMF.pure_map]
  | succ fuel ih =>
    rw [markedWalk, PMF.map_bind, kernelWalk_succ_first, PMF.bind_map]
    simp only [PMF.map_comp, Function.comp_def, ih]

noncomputable def repairKernel {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) : Option (RepairState N) → PMF (Option (RepairState N))
  | none => PMF.pure none
  | some s => if s.processed = univ then PMF.pure (some s)
    else (repairStep P trials s).law (fun q => q.answer h)

def repairFinish {N : ℕ} : Option (RepairState N) → Option (RepairState N)
  | none => none
  | some s => if s.processed = univ then some s else none

theorem repairMarkedKernel_state {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (u : Fin N) (s : Option (RepairState N)) :
    (repairMarkedKernel P h trials u s).map Prod.fst = repairKernel P h trials s := by
  cases s with
  | none => simp [repairMarkedKernel, repairKernel, PMF.pure_map]
  | some s =>
    by_cases ha : s.processed = univ
    · simp [repairMarkedKernel, repairKernel, ha, PMF.pure_map]
    · simp only [repairMarkedKernel, repairKernel, if_neg ha, PMF.map_comp, Function.comp_def]
      exact PMF.map_id _

theorem repairKernel_none_walk {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel : ℕ) :
    kernelWalk (repairKernel P h trials) fuel none = PMF.pure none := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simp [kernelWalk_succ_first, repairKernel, ih]

theorem repairKernel_finished_walk {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel : ℕ) (s : RepairState N) (ha : s.processed = univ) :
    kernelWalk (repairKernel P h trials) fuel (some s) = PMF.pure (some s) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simp [kernelWalk_succ_first, repairKernel, ha, ih]

theorem repairLoop_kernel_law {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel : ℕ) (s : RepairState N) :
    (kernelWalk (repairKernel P h trials) fuel (some s)).map repairFinish =
      (repairLoop P trials fuel s).law (fun q => q.answer h) := by
  induction fuel generalizing s with
  | zero =>
    by_cases ha : s.processed = univ <;> simp [kernelWalk, PMF.pure_map, repairFinish, repairLoop, ha, QueryProgram.law]
  | succ fuel ih =>
    by_cases ha : s.processed = univ
    · rw [repairKernel_finished_walk P h trials (fuel + 1) s ha]
      simp [PMF.pure_map, repairFinish, repairLoop, ha, QueryProgram.law]
    · rw [kernelWalk_succ_first]
      simp only [repairKernel, if_neg ha, PMF.map_bind, repairLoop, QueryProgram.law_bind]
      congr 1
      funext out
      cases out with
      | none => simp [repairKernel_none_walk, PMF.pure_map, repairFinish, QueryProgram.law]
      | some out => exact ih out

/-- Exact projection to the actual loop, including the final fuel check. -/
theorem repairMarkedWalk_loop_law {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials fuel : ℕ) (u : Fin N) (s : RepairState N) :
    (markedWalk (repairMarkedKernel P h trials u) fuel (some s)).map
      (fun out => repairFinish out.1) = (repairLoop P trials fuel s).law (fun q => q.answer h) := by
  have he : (fun x => (repairMarkedKernel P h trials u x).map Prod.fst) = repairKernel P h trials := by
    funext x
    exact repairMarkedKernel_state P h trials u x
  change (markedWalk (repairMarkedKernel P h trials u) fuel (some s)).map
    (repairFinish ∘ Prod.fst) = _
  rw [← PMF.map_comp, markedWalk_state_law, he]
  exact repairLoop_kernel_law P h trials fuel s

end GeneralizedSorting
