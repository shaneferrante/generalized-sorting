import GeneralizedSorting.RepairProbeFacts

namespace GeneralizedSorting

open Finset

def repairSingleAction {N : ℕ} {G : Input N} (P : PredictedEdges G) (s : RepairState N)
    (u v : Fin N) : QueryProgram G (RepairState N) :=
  (repairProbe P s u v).map (fun out => if out.2 then repairStore out.1 u (.single v) else out.1)

def repairPairAction {N : ℕ} {G : Input N} (P : PredictedEdges G) (s : RepairState N)
    (u v w : Fin N) : QueryProgram G (RepairState N) :=
  (repairProbe P s u v).bind (fun first =>
    (repairProbe P first.1 u w).map (fun second =>
      if first.2 && second.2 then repairStore second.1 u (.pair v w) else second.1))

def repairMaximumAction {N : ℕ} {G : Input N} (P : PredictedEdges G) (s : RepairState N)
    (u v : Fin N) : QueryProgram G (RepairState N) :=
  (repairProbe P s u v).map (fun out => if out.2 then repairAccept out.1 u else out.1)

theorem repairSingleAction_support {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s) (u v : Fin N) (out : RepairState N)
    (ho : out ∈ ((repairSingleAction P s u v).law (fun q => q.answer h)).support) :
    RepairInvariant P h out := by
  rw [repairSingleAction, QueryProgram.law_map] at ho
  obtain ⟨mid, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have hi := repairProbe_support P h s hs u v mid hm
  cases hb : mid.2 with
  | false => simpa [hb] using hi
  | true =>
    have hc := (repairProbe_true P h s u v mid hm hb).2
    simpa [hb] using repairStore_invariant P h mid.1 hi u (.single v) hc

theorem repairPairAction_support {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s) (u v w : Fin N) (out : RepairState N)
    (ho : out ∈ ((repairPairAction P s u v w).law (fun q => q.answer h)).support) :
    RepairInvariant P h out := by
  rw [repairPairAction, QueryProgram.law_bind] at ho
  obtain ⟨first, hf, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
  rw [QueryProgram.law_map] at ho
  obtain ⟨second, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have hi := repairProbe_support P h s hs u v first hf
  have hj := repairProbe_support P h first.1 hi u w second ht
  by_cases hb : first.2 = true ∧ second.2 = true
  · have hc : (RepairCertificate.pair v w).sound P h u :=
      ⟨(repairProbe_true P h s u v first hf hb.1).2,
       (repairProbe_true P h first.1 u w second ht hb.2).2⟩
    simpa [hb.1, hb.2] using repairStore_invariant P h second.1 hj u (.pair v w) hc
  · simpa [hb] using hj

theorem repairMaximumAction_support {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s) (u v : Fin N)
    (hmax : repairMaximum s.known s.processed (s.remaining u) = some v) (out : RepairState N)
    (ho : out ∈ ((repairMaximumAction P s u v).law (fun q => q.answer h)).support) :
    RepairInvariant P h out := by
  rw [repairMaximumAction, QueryProgram.law_map] at ho
  obtain ⟨mid, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have hi := repairProbe_support P h s hs u v mid hm
  cases hb : mid.2 with
  | false => simpa [hb] using hi
  | true =>
    obtain ⟨he, hc⟩ := repairProbe_true P h s u v mid hm hb
    have hall := repairMaximum_certifies h s.known s.processed (s.remaining u) hs.truthful hmax
      (mem_filter.mp hc).2.2
    have hi' := repairAccept_invariant P h mid.1 hi u (by simpa [he, repairAgree] using hall)
    simpa [hb] using hi'

theorem repairSingleAction_queries {N : ℕ} {G : Input N} (P : PredictedEdges G) (s : RepairState N)
    (u v : Fin N) : (repairSingleAction P s u v).queryCount ≤ 1 :=
  ((repairProbe P s u v).map_queries_le _).trans (repairProbe_queries P s u v)

theorem repairPairAction_queries {N : ℕ} {G : Input N} (P : PredictedEdges G) (s : RepairState N)
    (u v w : Fin N) : (repairPairAction P s u v w).queryCount ≤ 2 := by
  unfold repairPairAction
  apply (QueryProgram.bind_queries_le _ _ 1 ?_).trans
  · have hc := repairProbe_queries P s u v
    omega
  · intro first
    exact ((repairProbe P first.1 u w).map_queries_le _).trans (repairProbe_queries P first.1 u w)

theorem repairMaximumAction_queries {N : ℕ} {G : Input N} (P : PredictedEdges G) (s : RepairState N)
    (u v : Fin N) : (repairMaximumAction P s u v).queryCount ≤ 1 :=
  ((repairProbe P s u v).map_queries_le _).trans (repairProbe_queries P s u v)

theorem repairSingleAction_bits {N : ℕ} {G : Input N} (P : PredictedEdges G) (s : RepairState N)
    (u v : Fin N) : (repairSingleAction P s u v).bitCount = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact ((repairProbe P s u v).map_bits_le _).trans_eq (repairProbe_bits P s u v)

theorem repairPairAction_bits {N : ℕ} {G : Input N} (P : PredictedEdges G) (s : RepairState N)
    (u v w : Fin N) : (repairPairAction P s u v w).bitCount = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold repairPairAction
  apply (QueryProgram.bind_bits_le _ _ 0 ?_).trans
  · simp only [repairProbe_bits, Nat.zero_add, le_refl]
  · intro first
    exact ((repairProbe P first.1 u w).map_bits_le _).trans_eq (repairProbe_bits P first.1 u w)

theorem repairMaximumAction_bits {N : ℕ} {G : Input N} (P : PredictedEdges G) (s : RepairState N)
    (u v : Fin N) : (repairMaximumAction P s u v).bitCount = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact ((repairProbe P s u v).map_bits_le _).trans_eq (repairProbe_bits P s u v)

end GeneralizedSorting
