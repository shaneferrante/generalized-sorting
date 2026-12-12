import GeneralizedSorting.BucketSupport
import GeneralizedSorting.RowAccuracy

/-! Row accuracy rules out cap exhaustion. Each continued iteration certifies
at least T/2 distinct current edges; the remaining core pays for the progress.
No statistical assumption on the clean tests is needed for termination.
-/

namespace GeneralizedSorting

open Finset

def BucketProgress {N : ℕ} (initial : Finset (Fin N × Fin N)) (T step : ℕ)
    (s : BucketState N) : Prop :=
  s.status ≠ .failed ∧ (s.status = .running → step * T + 2 * s.core.card ≤ 2 * initial.card)

theorem bucketStep_progress {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (initial : Finset (Fin N × Fin N)) (T R confidence Du Dv r step : ℕ)
    (h : HiddenOrder G) (hr : 0 < r) (hacc : RowAccurate h entry.arcs r)
    (hT : 4 * Du * Dv ≤ r * T) (hinit : initial ⊆ entry.arcs)
    (hdegree : ∀ e ∈ initial, arcDegree entry.arcs e.1 ≤ Du ∧ arcDegree entry.arcs e.2 ≤ Dv)
    (s : BucketState N) (hs : BucketInvariant h initial T s) (hp : BucketProgress initial T step s)
    (out : BucketState N)
    (ho : out ∈ ((bucketStep entry T R confidence Du Dv s).law (fun q => q.answer h)).support) :
    BucketProgress initial T (step + 1) out := by
  unfold bucketStep at ho
  cases hstatus : s.status with
  | failed => exact (hp.1 hstatus).elim
  | finished =>
    simp only [hstatus, QueryProgram.law, PMF.mem_support_pure_iff] at ho
    subst out
    simp [BucketProgress, hstatus]
  | running =>
    have hnum := hp.2 hstatus
    simp only [hstatus] at ho
    split_ifs at ho with hempty
    · rw [QueryProgram.law, PMF.mem_support_pure_iff] at ho
      subst out
      simp [BucketProgress]
    · rw [QueryProgram.law_bind] at ho
      obtain ⟨tested, ht, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
      have hpeeled := bucketPeel_invariant h initial T s hs
      have hk := subsetTest_support_sound (entryQuery entry) (fun _ => true) h _ hpeeled.known _ R confidence tested ht
      unfold bucketAfterTest at ho
      cases hi : tested.2 with
      | none =>
        simp only [hi, QueryProgram.law, PMF.mem_support_pure_iff] at ho
        subst out
        simp [BucketProgress]
      | some i =>
        have hinv := arcTest_inversion entry _ _ R confidence h tested ht i hi
        have hd := hdegree _ (hpeeled.core hinv.1)
        have hguard : arcAt entry.arcs i ∈ (bucketPeel T s).core ∧
            arcDegree entry.arcs (arcAt entry.arcs i).1 ≤ Du ∧
            arcDegree entry.arcs (arcAt entry.arcs i).2 ≤ Dv := ⟨hinv.1, hd⟩
        simp only [hi, if_pos hguard] at ho
        rw [QueryProgram.law_map, expansionProgram_law, PMF.pure_map, PMF.mem_support_pure_iff] at ho
        subst out
        have hsub := hpeeled.core.trans hinit
        have hfew := residual_side_error_budget h entry.arcs (bucketPeel T s).core
          (arcAt entry.arcs i).1 (arcAt entry.arcs i).2 r T Du Dv hr hsub hacc hd.1 hd.2 hT
        have hmany := peel_core s.core T _ hinv.1
        have hgain := expansionOutcome_gain entry (bucketPeel T s).core tested.1
          (arcAt entry.arcs i).1 (arcAt entry.arcs i).2 h T hk.2 hsub hinv.1 hinv.2 hmany hfew
        have hcert := publicCertified_subset (bucketPeel T s).core
          (queryAllOutcome (fun q => q.answer h) (sideQueries entry (arcAt entry.arcs i).1 (arcAt entry.arcs i).2) tested.1)
          (arcAt entry.arcs i).1 (arcAt entry.arcs i).2
        have hdec := bucketExpanded_card_gain (bucketPeel T s) (arcAt entry.arcs i) _ T hcert hgain
        have hcore : (bucketPeel T s).core.card ≤ s.core.card := card_le_card (by
          intro e he
          have hu := mem_union_left (peel s.core T).2 he
          change e ∈ (peel s.core T).1 ∪ (peel s.core T).2 at hu
          rw [peel_partition] at hu
          exact hu)
        refine ⟨?_, ?_⟩
        · simp [bucketExpanded, bucketPeel, hstatus]
        · intro _
          nlinarith

theorem bucketIterate_progress {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (initial : Finset (Fin N × Fin N)) (T R confidence Du Dv r fuel step : ℕ)
    (h : HiddenOrder G) (hr : 0 < r) (hacc : RowAccurate h entry.arcs r)
    (hT : 4 * Du * Dv ≤ r * T) (hinit : initial ⊆ entry.arcs)
    (hdegree : ∀ e ∈ initial, arcDegree entry.arcs e.1 ≤ Du ∧ arcDegree entry.arcs e.2 ≤ Dv)
    (s : BucketState N) (hs : BucketInvariant h initial T s) (hp : BucketProgress initial T step s)
    (out : BucketState N)
    (ho : out ∈ ((bucketIterate entry T R confidence Du Dv fuel s).law (fun q => q.answer h)).support) :
    BucketProgress initial T (step + fuel) out := by
  induction fuel generalizing step s out with
  | zero =>
    simp only [bucketIterate, QueryProgram.law, PMF.mem_support_pure_iff] at ho
    subst out
    simpa using hp
  | succ fuel ih =>
    rw [bucketIterate, QueryProgram.law_bind] at ho
    obtain ⟨mid, hm, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    have hmid := (bucketStep_invariant entry initial T R confidence Du Dv h s hs mid hm).2
    have hprog := bucketStep_progress entry initial T R confidence Du Dv r step h hr hacc hT hinit hdegree s hs hp mid hm
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (step + 1) mid hmid hprog out ho

theorem processBucketProgram_finished {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (T R confidence Du Dv r : ℕ) (h : HiddenOrder G)
    (hpos : 0 < T) (hr : 0 < r) (hacc : RowAccurate h entry.arcs r)
    (hT : 4 * Du * Dv ≤ r * T) (hinit : P ⊆ entry.arcs)
    (hdegree : ∀ e ∈ P, arcDegree entry.arcs e.1 ≤ Du ∧ arcDegree entry.arcs e.2 ≤ Dv)
    (hQ : Compatible Q h.rank) (out : BucketState N)
    (ho : out ∈ ((processBucketProgram entry P Q T R confidence Du Dv).law (fun q => q.answer h)).support) :
    out.status = .finished := by
  rw [processBucketProgram, QueryProgram.law_map] at ho
  obtain ⟨raw, hraw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  have hp := bucketIterate_progress entry P T R confidence Du Dv r (2 * P.card / T + 1) 0 h
    hr hacc hT hinit hdegree (bucketInitial P Q) (bucketInitial_invariant h P Q T hQ)
    (by simp [BucketProgress, bucketInitial]) raw hraw
  cases hs : raw.status with
  | failed => exact (hp.1 hs).elim
  | running =>
    have hnum := hp.2 hs
    simp only [Nat.zero_add] at hnum
    have hdiv : 2 * P.card < (2 * P.card / T + 1) * T := by
      simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (2 * P.card) hpos
    omega
  | finished => simp [bucketFinalize, hs]

end GeneralizedSorting
