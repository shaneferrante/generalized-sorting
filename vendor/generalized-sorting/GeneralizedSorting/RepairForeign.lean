import GeneralizedSorting.RepairMark

namespace GeneralizedSorting
open Finset

theorem repairSingleAction_foreign {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v x : Fin N) (hx : x ≠ u) (out : RepairState N)
    (ho : out ∈ ((repairSingleAction P s u v).law (fun q => q.answer h)).support) :
    out.certificates x = s.certificates x := by
  rw [repairSingleAction, QueryProgram.law_map] at ho
  obtain ⟨mid, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have he := repairProbe_certificates P h s u v mid hm
  cases mid.2 <;> simp [repairStore, hx, he]

theorem repairPairAction_foreign {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v w x : Fin N) (hx : x ≠ u) (out : RepairState N)
    (ho : out ∈ ((repairPairAction P s u v w).law (fun q => q.answer h)).support) :
    out.certificates x = s.certificates x := by
  rw [repairPairAction, QueryProgram.law_bind] at ho
  obtain ⟨first, hf, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
  rw [QueryProgram.law_map] at ho
  obtain ⟨second, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have he := (repairProbe_certificates P h first.1 u w second ht).trans
    (repairProbe_certificates P h s u v first hf)
  by_cases hb : first.2 = true ∧ second.2 = true
  · simp [hb.1, hb.2, repairStore, hx, he]
  · simp [hb, he]

theorem repairMaximumAction_certificates {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v : Fin N) (out : RepairState N)
    (ho : out ∈ ((repairMaximumAction P s u v).law (fun q => q.answer h)).support) :
    out.certificates = s.certificates := by
  rw [repairMaximumAction, QueryProgram.law_map] at ho
  obtain ⟨mid, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have he := repairProbe_certificates P h s u v mid hm
  cases hb : mid.2 <;> simpa [hb, repairAccept] using he

theorem repairAt_foreign {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (s : RepairState N) (u x : Fin N) (hx : x ≠ u)
    (out : RepairState N)
    (ho : some out ∈ ((repairAt P trials s u).law (fun q => q.answer h)).support) :
    out.certificates x = s.certificates x := by
  unfold repairAt at ho
  split at ho
  next he =>
    simp only [QueryProgram.law, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
    subst out
    rfl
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
          rw [repairMaximumAction_certificates P h s u v next hn]
      next hpairs =>
        exact drawAction_support _ _ _ _ (fun (t : RepairState N) => t.certificates x = s.certificates x)
          (fun e _ t ht => repairPairAction_foreign P h s u e.1 e.2 x hx t ht) out ho
    next hout =>
      exact drawAction_support _ _ _ _ (fun (t : RepairState N) => t.certificates x = s.certificates x)
        (fun v _ t ht => repairSingleAction_foreign P h s u v x hx t ht) out ho

theorem repairAt_processed_mono {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (s : RepairState N) (hs : RepairInvariant P h s)
    (u : Fin N) (out : RepairState N)
    (ho : some out ∈ ((repairAt P trials s u).law (fun q => q.answer h)).support) :
    s.processed ⊆ out.processed := by
  rcases repairAt_processed P h trials s hs u out ho with he | ⟨he, _⟩
  · rw [he]
  · rw [he]; exact subset_insert _ _

theorem repairAt_foreign_moment {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (s : RepairState N) (hs : RepairInvariant P h s)
    (u x : Fin N) (hx : x ≠ u) :
    finiteExpect ((repairAt P trials s u).law (fun q => q.answer h))
      (fun out => out.elim 0 (fun t => repairWeight P h s t x)) ≤ repairRecordPotential P h s x := by
  apply le_trans ?_ (le_of_eq (finiteExpect_const
    ((repairAt P trials s u).law (fun q => q.answer h)) (repairRecordPotential P h s x : ℝ)))
  apply finiteExpect_mono_support
  intro out ho
  cases out with
  | none => simp only [Option.elim_none]; positivity
  | some out =>
    exact repairWeight_same P h s out x
      (card_le_card (repairAt_processed_mono P h trials s hs u out ho))
      (repairAt_foreign P h trials s u x hx out ho)

theorem repairMaximumAction_moment {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v x : Fin N) :
    finiteExpect ((repairMaximumAction P s u v).law (fun q => q.answer h))
      (fun out => repairWeight P h s out x) ≤ repairRecordPotential P h s x := by
  apply le_trans ?_ (le_of_eq (finiteExpect_const
    ((repairMaximumAction P s u v).law (fun q => q.answer h)) (repairRecordPotential P h s x : ℝ)))
  apply finiteExpect_mono_support
  intro out ho
  apply repairWeight_same P h s out x
  · apply card_le_card
    rcases repairMaximumAction_processed P h s u v out ho with he | he
    · rw [he]
    · rw [he]; exact subset_insert _ _
  · rw [repairMaximumAction_certificates P h s u v out ho]

end GeneralizedSorting
