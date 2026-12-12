import GeneralizedSorting.RepairCandidates

namespace GeneralizedSorting
open Finset

def RepairEndpoints {N : ℕ} (s : RepairState N) : Prop :=
  ∀ u v w, s.certificates u = .pair v w → v ∈ s.processed ∧ w ∈ s.processed

theorem repairEndpoints_transfer {N : ℕ} (s t : RepairState N) (hs : RepairEndpoints s)
    (hc : t.certificates = s.certificates) (ha : s.processed ⊆ t.processed) : RepairEndpoints t := by
  intro u v w he
  have hh := hs u v w (hc ▸ he)
  exact ⟨ha hh.1, ha hh.2⟩

theorem repairStore_endpoints {N : ℕ} (s : RepairState N) (hs : RepairEndpoints s)
    (u : Fin N) (c : RepairCertificate N)
    (hc : ∀ v w, c = .pair v w → v ∈ s.processed ∧ w ∈ s.processed) :
    RepairEndpoints (repairStore s u c) := by
  intro x v w he
  by_cases hx : x = u
  · subst x
    apply hc v w
    simpa [repairStore] using he
  · apply hs x v w
    simpa [repairStore, hx] using he

theorem repairProbe_endpoints {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (hs : RepairEndpoints s) (u v : Fin N)
    (out : RepairState N × Bool)
    (ho : out ∈ ((repairProbe P s u v).law (fun q => q.answer h)).support) : RepairEndpoints out.1 :=
  repairEndpoints_transfer s out.1 hs (repairProbe_certificates P h s u v out ho)
    (by rw [(repairProbe_monotone P h s u v out ho).1])

theorem repairSingleAction_endpoints {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (hs : RepairEndpoints s) (u v : Fin N)
    (out : RepairState N)
    (ho : out ∈ ((repairSingleAction P s u v).law (fun q => q.answer h)).support) : RepairEndpoints out := by
  rw [repairSingleAction, QueryProgram.law_map] at ho
  obtain ⟨mid, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have hi := repairProbe_endpoints P h s hs u v mid hm
  cases hb : mid.2 with
  | false => simpa [hb] using hi
  | true => simpa [hb] using repairStore_endpoints mid.1 hi u (.single v) (by intro x y hx; cases hx)

theorem repairPairAction_endpoints {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (hs : RepairEndpoints s) (u v w : Fin N)
    (hv : v ∈ s.processed) (hw : w ∈ s.processed) (out : RepairState N)
    (ho : out ∈ ((repairPairAction P s u v w).law (fun q => q.answer h)).support) : RepairEndpoints out := by
  rw [repairPairAction, QueryProgram.law_bind] at ho
  obtain ⟨first, hf, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
  rw [QueryProgram.law_map] at ho
  obtain ⟨second, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have hi := repairProbe_endpoints P h s hs u v first hf
  have hj := repairProbe_endpoints P h first.1 hi u w second ht
  have he := (repairProbe_monotone P h first.1 u w second ht).1.trans
    (repairProbe_monotone P h s u v first hf).1
  by_cases hb : first.2 = true ∧ second.2 = true
  · have hn := repairStore_endpoints second.1 hj u (.pair v w) (by
      intro x y hx
      cases hx
      exact he ▸ ⟨hv, hw⟩)
    simpa [hb.1, hb.2] using hn
  · simpa [hb] using hj

theorem repairMaximumAction_endpoints {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (hs : RepairEndpoints s) (u v : Fin N)
    (out : RepairState N)
    (ho : out ∈ ((repairMaximumAction P s u v).law (fun q => q.answer h)).support) : RepairEndpoints out := by
  rw [repairMaximumAction, QueryProgram.law_map] at ho
  obtain ⟨mid, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have hi := repairProbe_endpoints P h s hs u v mid hm
  cases hb : mid.2 with
  | false => simpa [hb] using hi
  | true => exact repairEndpoints_transfer mid.1 (repairAccept mid.1 u) hi rfl (subset_insert _ _)

theorem repairAt_endpoints {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (s : RepairState N) (hs : RepairEndpoints s)
    (u : Fin N) (out : RepairState N)
    (ho : some out ∈ ((repairAt P trials s u).law (fun q => q.answer h)).support) : RepairEndpoints out := by
  unfold repairAt at ho
  split at ho
  next he =>
    simp only [QueryProgram.law, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
    subst out
    exact repairEndpoints_transfer s (repairAccept s u) hs rfl (subset_insert _ _)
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
          exact repairMaximumAction_endpoints P h s hs u v next hn
      next hpairs =>
        apply drawAction_support _ _ _ _ RepairEndpoints ?_ out ho
        intro e he next hn
        have hp := (mem_repairPairs s u e).mp he
        exact repairPairAction_endpoints P h s hs u e.1 e.2 hp.2.2.2.2.1 hp.2.2.2.2.2.1 next hn
    next hout =>
      exact drawAction_support _ _ _ _ RepairEndpoints
        (fun v _ next hn => repairSingleAction_endpoints P h s hs u v next hn) out ho

theorem repairStep_endpoints {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (trials : ℕ) (s : RepairState N) (hs : RepairEndpoints s) (out : RepairState N)
    (ho : some out ∈ ((repairStep P trials s).law (fun q => q.answer h)).support) : RepairEndpoints out := by
  unfold repairStep at ho
  split at ho
  next he => simp [QueryProgram.law] at ho
  next u he => exact repairAt_endpoints P h trials s hs u out ho

theorem RepairReachable.endpoints {N : ℕ} {G : Input N} {P : PredictedEdges G}
    {h : HiddenOrder G} {trials : ℕ} {s : RepairState N} (hr : RepairReachable P h trials s) :
    RepairEndpoints s := by
  induction hr with
  | initial => intro u v w he; cases he
  | step hr ht ih => exact repairStep_endpoints P h trials _ ih _ ht

end GeneralizedSorting
