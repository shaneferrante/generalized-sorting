import GeneralizedSorting.RepairEndpoints
import GeneralizedSorting.RecordMoment

/-! Per-vertex record potential. These deterministic lemmas prepare the actual
one-step exponential-moment proof; that probability bridge is still separate. -/

namespace GeneralizedSorting
open Finset

noncomputable def repairSingleHorizon {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (k : ℕ) : RepairCertificate N → ℕ
  | .single v => max k (repairExpiry P h (.single v))
  | _ => k

noncomputable def repairPairHorizon {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (k : ℕ) : RepairCertificate N → ℕ
  | .pair v w => max k (repairExpiry P h (.pair v w))
  | _ => k

noncomputable def repairRecordPotential {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u : Fin N) : ℕ :=
  ((repairSinglePool P h u (repairSingleHorizon P h s.processed.card (s.certificates u))).card + 1) *
  ((repairPairPool P h u (repairPairHorizon P h s.processed.card (s.certificates u))).card + 1)

theorem repairRecordPotential_pos {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u : Fin N) : 1 ≤ repairRecordPotential P h s u := by
  unfold repairRecordPotential
  exact Nat.mul_pos (by omega) (by omega)

theorem repairRecordPotential_bound {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u : Fin N) :
    repairRecordPotential P h s u ≤ (N + 1) * (N ^ 2 + 1) := by
  unfold repairRecordPotential
  exact Nat.mul_le_mul (Nat.add_le_add_right (repairSinglePool_card P h u _) 1)
    (Nat.add_le_add_right (repairPairPool_card P h u _) 1)

theorem repairRecordPotential_mono {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s t : RepairState N) (u : Fin N)
    (ha : s.processed.card ≤ t.processed.card) (hc : t.certificates u = s.certificates u) :
    repairRecordPotential P h t u ≤ repairRecordPotential P h s u := by
  have hs : repairSingleHorizon P h s.processed.card (s.certificates u) ≤
      repairSingleHorizon P h t.processed.card (t.certificates u) := by
    rw [hc]
    cases s.certificates u <;> simp only [repairSingleHorizon]
    · exact ha
    · exact max_le_max_right _ ha
    · exact ha
  have hp : repairPairHorizon P h s.processed.card (s.certificates u) ≤
      repairPairHorizon P h t.processed.card (t.certificates u) := by
    rw [hc]
    cases s.certificates u <;> simp only [repairPairHorizon]
    · exact ha
    · exact ha
    · exact max_le_max_right _ ha
  exact Nat.mul_le_mul
    (Nat.add_le_add_right (card_le_card (repairSinglePool_antitone P h u hs)) 1)
    (Nat.add_le_add_right (card_le_card (repairPairPool_antitone P h u hp)) 1)

theorem repair_selected_horizons {N : ℕ} {G : Input N} {P : PredictedEdges G}
    {h : HiddenOrder G} {trials : ℕ} {s : RepairState N} (hr : RepairReachable P h trials s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) {u : Fin N}
    (hu : repairSelect s = some u) :
    repairSingleHorizon P h s.processed.card (s.certificates u) = s.processed.card ∧
    repairPairHorizon P h s.processed.card (s.certificates u) = s.processed.card := by
  have he := repair_reachable_certificate_expiry hr hcover (s.certificates u) (hr.endpoints u)
  have hl : repairExpiry P h (s.certificates u) ≤ s.processed.card := by
    exact le_of_not_gt (fun hk => (repairSelect_spec s hu).2 (he.mpr hk))
  cases hc : s.certificates u <;> simp only [hc] at hl ⊢
  · exact ⟨rfl, rfl⟩
  · exact ⟨max_eq_left hl, rfl⟩
  · exact ⟨rfl, max_eq_left hl⟩

theorem repairRecordPotential_selected {N : ℕ} {G : Input N} {P : PredictedEdges G}
    {h : HiddenOrder G} {trials : ℕ} {s : RepairState N} (hr : RepairReachable P h trials s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) {u : Fin N}
    (hu : repairSelect s = some u) :
    repairRecordPotential P h s u =
      ((repairSinglePool P h u s.processed.card).card + 1) *
      ((repairPairPool P h u s.processed.card).card + 1) := by
  obtain ⟨hs, hp⟩ := repair_selected_horizons hr hcover hu
  simp only [repairRecordPotential, hs, hp]

theorem repairSinglePool_max {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (u v : Fin N) (k : ℕ) :
    repairSinglePool P h u (max k (repairExpiry P h (.single v))) =
      recordFuture (repairSinglePool P h u k) (fun x => repairExpiry P h (.single x)) v := by
  ext x
  simp [repairSinglePool, recordFuture, and_assoc]

theorem repairPairPool_max {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (u : Fin N) (e : Fin N × Fin N) (k : ℕ) :
    repairPairPool P h u (max k (repairExpiry P h (.pair e.1 e.2))) =
      recordFuture (repairPairPool P h u k) (fun x => repairExpiry P h (.pair x.1 x.2)) e := by
  ext x
  simp [repairPairPool, recordFuture, and_assoc]

theorem repairRecordPotential_store_single {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v : Fin N) :
    repairRecordPotential P h (repairStore s u (.single v)) u =
      ((recordFuture (repairSinglePool P h u s.processed.card)
        (fun x => repairExpiry P h (.single x)) v).card + 1) *
      ((repairPairPool P h u s.processed.card).card + 1) := by
  simp [repairRecordPotential, repairStore, repairSingleHorizon, repairPairHorizon, repairSinglePool_max]

theorem repairRecordPotential_store_pair {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v w : Fin N) :
    repairRecordPotential P h (repairStore s u (.pair v w)) u =
      ((repairSinglePool P h u s.processed.card).card + 1) *
      ((recordFuture (repairPairPool P h u s.processed.card)
        (fun x => repairExpiry P h (.pair x.1 x.2)) (v, w)).card + 1) := by
  simp only [repairRecordPotential, repairStore, Function.update_self, repairSingleHorizon, repairPairHorizon]
  rw [repairPairPool_max P h u (v, w)]

end GeneralizedSorting
