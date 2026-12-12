import GeneralizedSorting.RepairStepMoment

namespace GeneralizedSorting
open Finset

theorem repairSingleAction_remaining {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v : Fin N) (out : RepairState N)
    (ho : out ∈ ((repairSingleAction P s u v).law (fun q => q.answer h)).support) :
    ∀ x, out.remaining x ⊆ s.remaining x := by
  rw [repairSingleAction, QueryProgram.law_map] at ho
  obtain ⟨mid, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have he := (repairProbe_monotone P h s u v mid hm).2.2
  cases hb : mid.2 <;> simpa [hb, repairStore] using he

theorem repairPairAction_remaining {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v w : Fin N) (out : RepairState N)
    (ho : out ∈ ((repairPairAction P s u v w).law (fun q => q.answer h)).support) :
    ∀ x, out.remaining x ⊆ s.remaining x := by
  rw [repairPairAction, QueryProgram.law_bind] at ho
  obtain ⟨first, hf, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
  rw [QueryProgram.law_map] at ho
  obtain ⟨second, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have he : ∀ x, second.1.remaining x ⊆ s.remaining x := fun x =>
    ((repairProbe_monotone P h first.1 u w second ht).2.2 x).trans
      ((repairProbe_monotone P h s u v first hf).2.2 x)
  by_cases hb : first.2 = true ∧ second.2 = true
  · simpa [hb.1, hb.2, repairStore] using he
  · simpa [hb] using he

theorem repairMaximumAction_remaining {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v : Fin N) (out : RepairState N)
    (ho : out ∈ ((repairMaximumAction P s u v).law (fun q => q.answer h)).support) :
    ∀ x, out.remaining x ⊆ s.remaining x := by
  rw [repairMaximumAction, QueryProgram.law_map] at ho
  obtain ⟨mid, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have he := (repairProbe_monotone P h s u v mid hm).2.2
  cases hb : mid.2 <;> simpa [hb, repairAccept] using he

theorem repairAt_remaining {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (s : RepairState N) (u : Fin N) (out : RepairState N)
    (ho : some out ∈ ((repairAt P trials s u).law (fun q => q.answer h)).support) :
    ∀ x, out.remaining x ⊆ s.remaining x := by
  unfold repairAt at ho
  split at ho
  next he =>
    simp only [QueryProgram.law, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
    subst out
    exact fun _ => Subset.rfl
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
          exact repairMaximumAction_remaining P h s u v next hn
      next hpairs =>
        exact drawAction_support _ _ _ _ (fun (t : RepairState N) => ∀ x, t.remaining x ⊆ s.remaining x)
          (fun e _ t ht => repairPairAction_remaining P h s u e.1 e.2 t ht) out ho
    next hout =>
      exact drawAction_support _ _ _ _ (fun (t : RepairState N) => ∀ x, t.remaining x ⊆ s.remaining x)
        (fun v _ t ht => repairSingleAction_remaining P h s u v t ht) out ho

theorem repairStep_monotone {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (s : RepairState N) (hs : RepairInvariant P h s) (out : RepairState N)
    (ho : some out ∈ ((repairStep P trials s).law (fun q => q.answer h)).support) :
    s.processed ⊆ out.processed ∧ ∀ x, out.remaining x ⊆ s.remaining x := by
  unfold repairStep at ho
  split at ho
  next he => simp [QueryProgram.law] at ho
  next u he => exact ⟨repairAt_processed_mono P h trials s hs u out ho, repairAt_remaining P h trials s u out ho⟩

end GeneralizedSorting
