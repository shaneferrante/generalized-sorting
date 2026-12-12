import GeneralizedSorting.RepairCanonical

namespace GeneralizedSorting
open Finset

theorem repairSingleAction_known {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v : Fin N) (out : RepairState N)
    (ho : out ∈ ((repairSingleAction P s u v).law (fun q => q.answer h)).support) :
    s.known ⊆ out.known := by
  rw [repairSingleAction, QueryProgram.law_map] at ho
  obtain ⟨mid, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have he := (repairProbe_monotone P h s u v mid hm).2.1
  cases hb : mid.2 <;> simpa [hb, repairStore] using he

theorem repairPairAction_known {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v w : Fin N) (out : RepairState N)
    (ho : out ∈ ((repairPairAction P s u v w).law (fun q => q.answer h)).support) :
    s.known ⊆ out.known := by
  rw [repairPairAction, QueryProgram.law_bind] at ho
  obtain ⟨first, hf, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
  rw [QueryProgram.law_map] at ho
  obtain ⟨second, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have he := (repairProbe_monotone P h s u v first hf).2.1.trans
    (repairProbe_monotone P h first.1 u w second ht).2.1
  by_cases hb : first.2 = true ∧ second.2 = true
  · simpa [hb.1, hb.2, repairStore] using he
  · simpa [hb] using he

theorem repairMaximumAction_known {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v : Fin N) (out : RepairState N)
    (ho : out ∈ ((repairMaximumAction P s u v).law (fun q => q.answer h)).support) :
    s.known ⊆ out.known := by
  rw [repairMaximumAction, QueryProgram.law_map] at ho
  obtain ⟨mid, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have he := (repairProbe_monotone P h s u v mid hm).2.1
  cases hb : mid.2 with
  | false => simpa [hb] using he
  | true => exact he.trans (subset_union_left)

theorem repairAt_known {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (s : RepairState N) (u : Fin N) (out : RepairState N)
    (ho : some out ∈ ((repairAt P trials s u).law (fun q => q.answer h)).support) :
    s.known ⊆ out.known := by
  unfold repairAt at ho
  split at ho
  next he =>
    simp only [QueryProgram.law, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
    subst out
    exact subset_union_left
  next he =>
    split at ho
    next hout =>
      split at ho
      next hpairs =>
        split at ho
        next hmax => simp [QueryProgram.law] at ho
        next v hmax =>
          rw [QueryProgram.law_map] at ho
          obtain ⟨next, hn, he⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
          have he' := Option.some.inj he
          subst out
          exact repairMaximumAction_known P h s u v next hn
      next hpairs =>
        exact drawAction_support _ _ _ _ (fun (t : RepairState N) => s.known ⊆ t.known)
          (fun e _ t ht => repairPairAction_known P h s u e.1 e.2 t ht) out ho
    next hout =>
      exact drawAction_support _ _ _ _ (fun (t : RepairState N) => s.known ⊆ t.known)
        (fun v _ t ht => repairSingleAction_known P h s u v t ht) out ho

theorem repairStep_known {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (s out : RepairState N)
    (ho : some out ∈ ((repairStep P trials s).law (fun q => q.answer h)).support) :
    s.known ⊆ out.known := by
  unfold repairStep at ho
  split at ho
  next he => simp [QueryProgram.law] at ho
  next u he => exact repairAt_known P h trials s u out ho

/-- A finite successful prefix of actual repair steps; later rejection or query
truncation need not result in a successful full run. -/
inductive RepairReachable {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) : RepairState N → Prop
  | initial : RepairReachable P h trials (repairInitial P)
  | step {s t : RepairState N} : RepairReachable P h trials s →
      some t ∈ ((repairStep P trials s).law (fun q => q.answer h)).support →
      RepairReachable P h trials t

theorem RepairReachable.invariant {N : ℕ} {G : Input N} {P : PredictedEdges G}
    {h : HiddenOrder G} {trials : ℕ} {s : RepairState N} (hr : RepairReachable P h trials s) :
    RepairInvariant P h s := by
  induction hr with
  | initial => exact repairInitial_invariant P h
  | step _ ht ih => exact repairStep_support P h trials _ ih _ ht

theorem RepairReachable.schedule {N : ℕ} {G : Input N} {P : PredictedEdges G}
    {h : HiddenOrder G} {trials : ℕ} {s : RepairState N} (hr : RepairReachable P h trials s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) :
    s.processed = repairSchedule P h s.processed.card := by
  induction hr with
  | initial => rfl
  | step hr ht ih => exact repairStep_schedule P h trials _ hr.invariant hcover ih _ ht

/-- Equal numbers of accepted vertices give identical processed sets, even for
independent runs with different bounded-sampling parameters. -/
theorem repair_reachable_same_stage {N : ℕ} {G : Input N} {P : PredictedEdges G}
    {h : HiddenOrder G} {r t : ℕ} {s z : RepairState N}
    (hs : RepairReachable P h r s) (hz : RepairReachable P h t z)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v)
    (hc : s.processed.card = z.processed.card) : s.processed = z.processed := by
  rw [hs.schedule hcover, hz.schedule hcover, hc]

theorem repairLoop_reachable {N : ℕ} {G : Input N} {P : PredictedEdges G}
    {h : HiddenOrder G} {trials : ℕ} (fuel : ℕ) (s : RepairState N)
    (hr : RepairReachable P h trials s) (out : RepairState N)
    (ho : some out ∈ ((repairLoop P trials fuel s).law (fun q => q.answer h)).support) :
    RepairReachable P h trials out := by
  induction fuel generalizing s with
  | zero =>
    simp only [repairLoop] at ho
    split at ho
    next he =>
      simp only [QueryProgram.law, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
      exact ho ▸ hr
    next he => simp [QueryProgram.law] at ho
  | succ fuel ih =>
    simp only [repairLoop] at ho
    split at ho
    next he =>
      simp only [QueryProgram.law, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
      exact ho ▸ hr
    next he =>
      rw [QueryProgram.law_bind] at ho
      obtain ⟨mid, hm, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
      cases mid with
      | none => simp [QueryProgram.law] at ho
      | some mid => exact ih mid (hr.step hm) ho


end GeneralizedSorting
