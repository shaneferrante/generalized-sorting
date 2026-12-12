import GeneralizedSorting.RepairActivity

namespace GeneralizedSorting
open Finset

theorem repairSingleAction_processed {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v : Fin N) (out : RepairState N)
    (ho : out ∈ ((repairSingleAction P s u v).law (fun q => q.answer h)).support) :
    out.processed = s.processed := by
  rw [repairSingleAction, QueryProgram.law_map] at ho
  obtain ⟨mid, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have he := (repairProbe_monotone P h s u v mid hm).1
  cases hb : mid.2 <;> simpa [hb, repairStore] using he

theorem repairPairAction_processed {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v w : Fin N) (out : RepairState N)
    (ho : out ∈ ((repairPairAction P s u v w).law (fun q => q.answer h)).support) :
    out.processed = s.processed := by
  rw [repairPairAction, QueryProgram.law_bind] at ho
  obtain ⟨first, hf, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
  rw [QueryProgram.law_map] at ho
  obtain ⟨second, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have he := (repairProbe_monotone P h first.1 u w second ht).1.trans
    (repairProbe_monotone P h s u v first hf).1
  by_cases hb : first.2 = true ∧ second.2 = true
  · simpa [hb.1, hb.2, repairStore] using he
  · simpa [hb] using he

theorem repairMaximumAction_processed {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v : Fin N) (out : RepairState N)
    (ho : out ∈ ((repairMaximumAction P s u v).law (fun q => q.answer h)).support) :
    out.processed = s.processed ∨ out.processed = insert u s.processed := by
  rw [repairMaximumAction, QueryProgram.law_map] at ho
  obtain ⟨mid, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have he := (repairProbe_monotone P h s u v mid hm).1
  cases hb : mid.2 with
  | false => exact Or.inl (by simpa [hb] using he)
  | true => exact Or.inr (by simp [repairAccept, he])

/-- A successful step either preserves the processed set or inserts its selected
vertex, which must already be active before the step. -/
theorem repairAt_processed {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (s : RepairState N) (hs : RepairInvariant P h s)
    (u : Fin N) (out : RepairState N)
    (ho : some out ∈ ((repairAt P trials s u).law (fun q => q.answer h)).support) :
    out.processed = s.processed ∨
      out.processed = insert u s.processed ∧ RepairActive P h s.known s.processed u := by
  unfold repairAt at ho
  split at ho
  next hempty =>
    simp only [QueryProgram.law, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
    subst out
    exact Or.inr ⟨rfl, repair_ideal_active P h s hs u (by simp [hempty]) (by simp [hempty])⟩
  next hnonempty =>
    split at ho
    next hout =>
      split at ho
      next hpairs =>
        have ha := repair_ideal_active P h s hs u (repairOutside_empty s u hout)
          (repairPairs_empty_chain s u hout hpairs)
        split at ho
        next hmax => simp [QueryProgram.law] at ho
        next v hmax =>
          rw [QueryProgram.law_map] at ho
          obtain ⟨next, hn, he⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
          have he' := Option.some.inj he
          subst out
          exact (repairMaximumAction_processed P h s u v next hn).imp_right (fun hp => ⟨hp, ha⟩)
      next hpairs =>
        exact Or.inl (drawAction_support _ _ _ _ (fun next => next.processed = s.processed)
          (fun e _ next hn => repairPairAction_processed P h s u e.1 e.2 next hn) out ho)
    next hout =>
      exact Or.inl (drawAction_support _ _ _ _ (fun next => next.processed = s.processed)
        (fun v _ next hn => repairSingleAction_processed P h s u v next hn) out ho)

theorem repairStep_processed {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (s : RepairState N) (hs : RepairInvariant P h s)
    (out : RepairState N)
    (ho : some out ∈ ((repairStep P trials s).law (fun q => q.answer h)).support) :
    out.processed = s.processed ∨ ∃ u,
      repairSelect s = some u ∧ u ∉ s.processed ∧ out.processed = insert u s.processed ∧
      RepairActive P h s.known s.processed u := by
  unfold repairStep at ho
  split at ho
  next he => simp [QueryProgram.law] at ho
  next u he =>
    exact (repairAt_processed P h trials s hs u out ho).imp_right
      (fun hp => ⟨u, he, (repairSelect_spec s he).1, hp⟩)

end GeneralizedSorting
