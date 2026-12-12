import GeneralizedSorting.RepairActionLaws
import GeneralizedSorting.DrawMoment

namespace GeneralizedSorting
open Finset

def repairMark {N : ℕ} (s t : RepairState N) (u : Fin N) : Bool :=
  decide (s.certificates u ≠ t.certificates u)

noncomputable def repairWeight {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s t : RepairState N) (u : Fin N) : ℝ :=
  (if repairMark s t u then 2 else 1) * repairRecordPotential P h t u

theorem repairWeight_nonneg {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s t : RepairState N) (u : Fin N) : 0 ≤ repairWeight P h s t u := by
  unfold repairWeight
  split <;> positivity

theorem repairWeight_le_twice {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s t : RepairState N) (u : Fin N) :
    repairWeight P h s t u ≤ 2 * repairRecordPotential P h t u := by
  unfold repairWeight
  split
  · exact le_rfl
  · have hn : (0 : ℝ) ≤ repairRecordPotential P h t u := by positivity
    nlinarith

theorem repairWeight_same {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s t : RepairState N) (u : Fin N)
    (ha : s.processed.card ≤ t.processed.card) (hc : t.certificates u = s.certificates u) :
    repairWeight P h s t u ≤ repairRecordPotential P h s u := by
  simp only [repairWeight, repairMark, hc, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
    if_false, one_mul]
  exact_mod_cast repairRecordPotential_mono P h s t u ha hc

theorem repairRecordPotential_congr {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s t : RepairState N) (u : Fin N)
    (ha : s.processed = t.processed) (hc : s.certificates u = t.certificates u) :
    repairRecordPotential P h s u = repairRecordPotential P h t u := by
  simp only [repairRecordPotential, ha, hc]

theorem repairWeight_reject {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v x : Fin N) :
    repairWeight P h s (repairReject s u v) x = repairRecordPotential P h s x := by
  simp [repairWeight, repairMark, repairReject, repairRecordPotential]

noncomputable def singleRecordScore {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v : Fin N) : ℝ :=
  (if v ∈ correctIncoming P h u then
    2 * ((recordFuture (repairSinglePool P h u s.processed.card)
      (fun x => repairExpiry P h (.single x)) v).card + 1 : ℝ)
   else (repairSinglePool P h u s.processed.card).card + 1) *
    ((repairPairPool P h u s.processed.card).card + 1)

noncomputable def pairRecordScore {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u : Fin N) (e : Fin N × Fin N) : ℝ :=
  ((repairSinglePool P h u s.processed.card).card + 1 : ℝ) *
  (if e.1 ∈ correctIncoming P h u ∧ e.2 ∈ correctIncoming P h u then
    2 * ((recordFuture (repairPairPool P h u s.processed.card)
      (fun x => repairExpiry P h (.pair x.1 x.2)) e).card + 1 : ℝ)
   else (repairPairPool P h u s.processed.card).card + 1)

theorem singleRecordScore_nonneg {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u v : Fin N) : 0 ≤ singleRecordScore P h s u v := by
  unfold singleRecordScore
  split <;> positivity

theorem pairRecordScore_nonneg {N : ℕ} {G : Input N} (P : PredictedEdges G)
    (h : HiddenOrder G) (s : RepairState N) (u : Fin N) (e : Fin N × Fin N) :
    0 ≤ pairRecordScore P h s u e := by
  unfold pairRecordScore
  split <;> positivity

theorem repairSingleAction_weight {N : ℕ} {G : Input N} {P : PredictedEdges G}
    {h : HiddenOrder G} {trials : ℕ} {s : RepairState N} (hr : RepairReachable P h trials s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) {u : Fin N}
    (hu : repairSelect s = some u) (v : Fin N) (hp : (v, u) ∈ P.arcs) :
    finiteExpect ((repairSingleAction P s u v).law (fun q => q.answer h))
      (fun t => repairWeight P h s t u) ≤ singleRecordScore P h s u v := by
  rw [repairSingleAction_law P h s u v hp]
  by_cases hv : v ∈ correctIncoming P h u
  · rw [if_pos hv, finiteExpect_pure]
    apply (repairWeight_le_twice P h s _ u).trans_eq
    rw [repairRecordPotential_store_single]
    simp only [singleRecordScore, if_pos hv, repairAgree, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  · rw [if_neg hv, finiteExpect_pure, repairWeight_reject, repairRecordPotential_selected hr hcover hu]
    simp [singleRecordScore, hv]

theorem repairPairAction_weight {N : ℕ} {G : Input N} {P : PredictedEdges G}
    {h : HiddenOrder G} {trials : ℕ} {s : RepairState N} (hr : RepairReachable P h trials s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) {u : Fin N}
    (hu : repairSelect s = some u) (v w : Fin N) (hv : (v, u) ∈ P.arcs) (hw : (w, u) ∈ P.arcs) :
    finiteExpect ((repairPairAction P s u v w).law (fun q => q.answer h))
      (fun t => repairWeight P h s t u) ≤ pairRecordScore P h s u (v, w) := by
  rw [repairPairAction_law P h s u v w hv hw]
  by_cases hv' : v ∈ correctIncoming P h u
  · by_cases hw' : w ∈ correctIncoming P h u
    · simp only [hv', hw', if_true, and_self, finiteExpect_pure]
      apply (repairWeight_le_twice P h s _ u).trans_eq
      rw [repairRecordPotential_store_pair]
      simp only [pairRecordScore, hv', hw', if_true, and_self, repairAgree,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [hv', hw', if_true, if_false, and_false, finiteExpect_pure]
      have he : repairWeight P h s (repairReject (repairAgree s u v) u w) u = repairRecordPotential P h s u := by
        simp [repairWeight, repairMark, repairReject, repairAgree, repairRecordPotential]
      rw [he, repairRecordPotential_selected hr hcover hu]
      simp [pairRecordScore, hv', hw']
  · by_cases hw' : w ∈ correctIncoming P h u <;>
      simp only [hv', hw', if_true, if_false, false_and, finiteExpect_pure]
    · have he : repairWeight P h s (repairAgree (repairReject s u v) u w) u = repairRecordPotential P h s u := by
        simp [repairWeight, repairMark, repairReject, repairAgree, repairRecordPotential]
      rw [he, repairRecordPotential_selected hr hcover hu]
      simp [pairRecordScore, hv']
    · have he : repairWeight P h s (repairReject (repairReject s u v) u w) u = repairRecordPotential P h s u := by
        simp [repairWeight, repairMark, repairReject, repairRecordPotential]
      rw [he, repairRecordPotential_selected hr hcover hu]
      simp [pairRecordScore, hv']

end GeneralizedSorting
