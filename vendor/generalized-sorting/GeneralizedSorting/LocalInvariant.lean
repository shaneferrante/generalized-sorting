import GeneralizedSorting.TestSupport

/-! The actual learner's truth, reference-error, shared-potential and progress
invariants. The invariant is analysis only; its real logarithm is never run.
-/

namespace GeneralizedSorting

def localMistakeCap (N : ℕ) : ℕ := 4 * N * Nat.clog 2 (N + 1)

theorem log_nat_le_clog (N : ℕ) : Real.log N ≤ (Nat.clog 2 (N + 1) : ℝ) := by
  by_cases hn : N = 0
  · simp [hn]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hpow : (N + 1 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (N + 1) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (N + 1)
  have hlog := Real.log_le_log hN (le_trans (by linarith : (N : ℝ) ≤ N + 1) hpow)
  rw [Real.log_pow] at hlog
  have htwo := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hmult := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith)
    (show (0 : ℝ) ≤ Nat.clog 2 (N + 1) by positivity)
  linarith

theorem extensionPotential_cap {N : ℕ} (Q : Finset (Fin N × Fin N)) [Nonempty (Extension Q)] :
    4 * extensionPotential Q ≤ (localMistakeCap N : ℝ) := by
  have h := extensionPotential_le Q
  have hl := mul_le_mul_of_nonneg_left (log_nat_le_clog N) (show (0 : ℝ) ≤ N by positivity)
  unfold localMistakeCap
  push_cast
  linarith

theorem extensionPotential_mono {N : ℕ} {Q R : Finset (Fin N × Fin N)}
    [Nonempty (Extension R)] (hQR : Q ⊆ R) : extensionPotential R ≤ extensionPotential Q := by
  have hR : (0 : ℝ) < extensionCount R := by exact_mod_cast extensionCount_pos R
  exact Real.log_le_log hR (by exact_mod_cast extensionCount_mono hQR)

def edgeLabels {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G) (p : PairPrediction N) :
    Fin m → Bool := fun i => p (edgeAt i).tail (edgeAt i).head

structure LocalGood {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r step : ℕ)
    (s : LocalState N m H) : Prop where
  known : Compatible s.known h.rank
  reference : ∀ v, v.val < s.row.val →
    3 * r * (disagreements (rows v) (s.reference v) (fun i => (edgeAt i).answer h)).card ≤ (rows v).card
  potential : 4 * extensionPotential s.known + (s.mistakes.val : ℝ) ≤ (H : ℝ)
  status : match s.status with
    | .running => step ≤ s.row.val + s.mistakes.val
    | .failed => False
    | .finished p => ∀ v, r * (disagreements (rows v) (edgeLabels edgeAt p)
        (fun i => (edgeAt i).answer h)).card ≤ (rows v).card

def LocalSuccess {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r : ℕ) (s : LocalState N m H) : Prop :=
  Compatible s.known h.rank ∧
    ∃ p, s.status = .finished p ∧ ∀ v, r * (disagreements (rows v) (edgeLabels edgeAt p)
      (fun i => (edgeAt i).answer h)).card ≤ (rows v).card

theorem localInitial_good {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r : ℕ)
    (Q : Finset (Fin N × Fin N)) (hQ : Compatible Q h.rank) :
    LocalGood edgeAt rows h r 0 (localInitial (H := localMistakeCap N) Q) := by
  haveI : Nonempty (Extension Q) := ⟨⟨h.rank, hQ⟩⟩
  refine ⟨hQ, ?_, ?_, by simp [localInitial]⟩
  · intro v hv
    simp [localInitial] at hv
  · simpa [localInitial] using extensionPotential_cap Q

theorem localGood_finalized {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r : ℕ) (s : LocalState N m H)
    (hg : LocalGood edgeAt rows h r (N + H + 1) s) :
    LocalSuccess edgeAt rows h r (localFinalize s) := by
  refine ⟨?_, ?_⟩
  · cases hs : s.status <;> simpa [localFinalize, localFail, hs] using hg.known
  have hs := hg.status
  cases he : s.status with
  | running => simp only [he] at hs; have := s.row.isLt; have := s.mistakes.isLt; omega
  | failed => simp [he] at hs
  | finished p => exact ⟨p, by simp [localFinalize, he], by simpa [he] using hs⟩

theorem localGood_charge {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r step : ℕ) (s : LocalState N m H)
    (hg : LocalGood edgeAt rows h r step s) (hs : s.status = .running)
    (Q : Finset (Fin N × Fin N)) (hQ : Compatible Q h.rank)
    (hshrink : 4 * extensionCount Q ≤ 3 * extensionCount s.known) :
    LocalGood edgeAt rows h r (step + 1) (localCharge s Q) := by
  haveI : Nonempty (Extension Q) := ⟨⟨h.rank, hQ⟩⟩
  have hd := extensionPotential_drop s.known Q (extensionCount_pos Q) hshrink
  have hz := extensionPotential_nonneg Q
  have hp := hg.potential
  have hroom : s.mistakes.val < H := by
    have hreal : (s.mistakes.val : ℝ) < H := by linarith
    exact_mod_cast hreal
  have hprogress := hg.status
  simp only [hs] at hprogress
  unfold localCharge
  rw [dif_pos hroom]
  refine ⟨hQ, hg.reference, ?_, ?_⟩
  · dsimp
    push_cast
    linarith
  · simpa [hs, Nat.add_assoc] using Nat.succ_le_succ hprogress

theorem localGood_reference {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r step : ℕ) (s : LocalState N m H)
    (hg : LocalGood edgeAt rows h r step s) (hs : s.status = .running) (hrow : s.row.val < N)
    (p : Fin m → Bool) (Q : Finset (Fin N × Fin N)) (hQ : Compatible Q h.rank) (hsub : s.known ⊆ Q)
    (haccurate : 3 * r * (disagreements (rows ⟨s.row.val, hrow⟩) p
      (fun i => (edgeAt i).answer h)).card ≤ (rows ⟨s.row.val, hrow⟩).card) :
    LocalGood edgeAt rows h r (step + 1) (localReferenceResponse s hrow p (Q, none)) := by
  haveI : Nonempty (Extension Q) := ⟨⟨h.rank, hQ⟩⟩
  have hpot := extensionPotential_mono hsub
  have hp := hg.potential
  have hprogress := hg.status
  simp only [hs] at hprogress
  refine ⟨hQ, ?_, ?_, ?_⟩
  · intro v hv
    change v.val < s.row.val + 1 at hv
    change 3 * r * (disagreements (rows v)
      (Function.update s.reference ⟨s.row.val, hrow⟩ p v) _).card ≤ _
    by_cases he : v = ⟨s.row.val, hrow⟩
    · subst v
      simpa using haccurate
    · rw [Function.update_of_ne he]
      apply hg.reference
      have hne : v.val ≠ s.row.val := by intro hh; exact he (Fin.ext hh)
      omega
  · change 4 * extensionPotential Q + (s.mistakes.val : ℝ) ≤ H
    linarith
  · change (match s.status with
      | .running => step + 1 ≤ s.row.val + 1 + s.mistakes.val
      | .failed => False
      | .finished p => _) -- the running case is the only possible case here
    rw [hs]
    omega

theorem localGood_finish {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G) (r step : ℕ) (s : LocalState N m H)
    (hg : LocalGood edgeAt rows h r step s) (hrow : ¬s.row.val < N) (p : PairPrediction N)
    (hclose : findBadRow rows s.reference (edgeLabels edgeAt p) r = none) :
    LocalGood edgeAt rows h r (step + 1) { s with status := .finished p } := by
  refine ⟨hg.known, hg.reference, hg.potential, ?_⟩
  intro v
  apply row_error_bound
  · exact hg.reference v (by have := v.isLt; omega)
  · exact findBadRow_none rows s.reference (edgeLabels edgeAt p) r hclose v

end GeneralizedSorting
