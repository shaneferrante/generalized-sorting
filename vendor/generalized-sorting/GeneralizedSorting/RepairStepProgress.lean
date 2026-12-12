import GeneralizedSorting.RepairActionProgress

namespace GeneralizedSorting

open Finset

theorem repairAt_progress {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (trials : ℕ) (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (u : Fin N)
    (hu : u ∈ repairEligible s) (out : RepairState N)
    (ho : some out ∈ ((repairAt P trials s u).law (fun q => q.answer h)).support) :
    repairPotential out < repairPotential s := by
  have hua : u ∉ s.processed := (mem_filter.mp hu).2.1
  unfold repairAt at ho
  split at ho
  next hempty =>
    simp only [QueryProgram.law, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
    subst out
    exact repairPotential_accept s _ u hua rfl
  next hnonempty =>
    split at ho
    next hout =>
      split at ho
      next hpairs =>
        split at ho
        next hmax => simp [QueryProgram.law] at ho
        next v hmax =>
          rw [QueryProgram.law_map] at ho
          obtain ⟨next, hn, he⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
          have he' : next = out := Option.some.inj he
          exact he' ▸ repairMaximumAction_progress P h s hs hcover u v hua hmax next hn
      next hpairs =>
        exact drawAction_support _ _ _ _ (fun next => repairPotential next < repairPotential s)
          (fun e he next hn => repairPairAction_progress P h s hs hcover u e.1 e.2 hu he next hn) out ho
    next hout =>
      exact drawAction_support _ _ _ _ (fun next => repairPotential next < repairPotential s)
        (fun v hv next hn => repairSingleAction_progress P h s hs hcover u v hu hv next hn) out ho

theorem repairStep_progress {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (trials : ℕ) (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (out : RepairState N)
    (ho : some out ∈ ((repairStep P trials s).law (fun q => q.answer h)).support) :
    repairPotential out < repairPotential s := by
  unfold repairStep at ho
  split at ho
  next he => simp [QueryProgram.law] at ho
  next u he =>
    have hu := repairSelect_spec s he
    exact repairAt_progress P h trials s hs hcover u (mem_filter.mpr ⟨mem_univ _, hu⟩) out ho

end GeneralizedSorting
