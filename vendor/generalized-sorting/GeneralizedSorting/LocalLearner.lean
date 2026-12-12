import GeneralizedSorting.SubsetTest

/-! Actual capped reference-row learner and reconciliation control.
All oracle branches have defined behavior, including inconsistent answers.
The cost bounds below count every request, including repeat/cached queries.
-/

namespace GeneralizedSorting

inductive LocalStatus (N : ℕ) where
  | running
  | failed
  | finished : PairPrediction N → LocalStatus N
  deriving Fintype, DecidableEq

structure LocalState (N m H : ℕ) where
  known : Finset (Fin N × Fin N)
  reference : Fin N → Fin m → Bool
  row : Fin (N + 1)
  mistakes : Fin (H + 1)
  status : LocalStatus N
  deriving Fintype, DecidableEq

def localInitial {N m H : ℕ} (Q : Finset (Fin N × Fin N)) : LocalState N m H :=
  ⟨Q, fun _ _ => false, 0, 0, .running⟩

def localFail {N m H : ℕ} (s : LocalState N m H) : LocalState N m H :=
  { s with status := .failed }

def localCharge {N m H : ℕ} (s : LocalState N m H)
    (Q : Finset (Fin N × Fin N)) : LocalState N m H :=
  if hb : s.mistakes.val < H then
    { s with known := Q, mistakes := ⟨s.mistakes.val + 1, by omega⟩ }
  else { s with known := Q, status := .failed }

def localReferenceResponse {N m H : ℕ} (s : LocalState N m H) (hr : s.row.val < N)
    (prediction : Fin m → Bool) (output : TestOutput N m) : LocalState N m H :=
  match output.2 with
  | none =>
    { s with
      known := output.1
      row := ⟨s.row.val + 1, by omega⟩
      reference := Function.update s.reference ⟨s.row.val, hr⟩ prediction }
  | some _ => localCharge s output.1

def localReconcileResponse {N m H : ℕ} (s : LocalState N m H)
    (output : TestOutput N m) : LocalState N m H :=
  match output.2 with
  | none => { s with known := output.1, status := .failed }
  | some _ => localCharge s output.1

def localAfterPrediction {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (r confidence : ℕ) (s : LocalState N m H)
    (predicted : Option (PairPrediction N)) : QueryProgram G (LocalState N m H) :=
  match predicted with
  | none => .ret (localFail s)
  | some p =>
    let labels := fun i => p (edgeAt i).tail (edgeAt i).head
    if hr : s.row.val < N then
      (subsetTestProgram edgeAt labels s.known (rows ⟨s.row.val, hr⟩) (6 * r) confidence).map
        (localReferenceResponse s hr labels)
    else
      match findBadRow rows s.reference labels r with
      | none => .ret { s with status := .finished p }
      | some v =>
        (subsetTestProgram edgeAt labels s.known
          (disagreements (rows v) labels (s.reference v)) 4 confidence).map
          (localReconcileResponse s)

def localStep {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (r confidence : ℕ) (s : LocalState N m H) :
    QueryProgram G (LocalState N m H) :=
  match s.status with
  | .failed => .ret s
  | .finished _ => .ret s
  | .running => (QueryProgram.fromBits G (safePredictionProgram s.known confidence)).bind
      (localAfterPrediction edgeAt rows r confidence s)

def localIterate {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (r confidence : ℕ) :
    ℕ → LocalState N m H → QueryProgram G (LocalState N m H)
  | 0, s => .ret s
  | fuel + 1, s => (localStep edgeAt rows r confidence s).bind
      (localIterate edgeAt rows r confidence fuel)

def localFinalize {N m H : ℕ} (s : LocalState N m H) : LocalState N m H :=
  match s.status with
  | .running => localFail s
  | _ => s

def localLearnerProgram {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (r confidence H : ℕ) (Q : Finset (Fin N × Fin N)) :
    QueryProgram G (LocalState N m H) :=
  (localIterate edgeAt rows r confidence (N + H + 1) (localInitial Q)).map localFinalize

theorem subsetTestProgram_bits_coarse {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (Q : Finset (Fin N × Fin N)) (S : Finset (Fin m))
    (R confidence cap : ℕ) (hR : R ≤ cap) :
    (subsetTestProgram edgeAt prediction Q S R confidence).bitCount ≤ cap ^ 2 * confidence * m := by
  apply (subsetTestProgram_bits _ _ _ _ _ _).trans
  have hc : Nat.clog 2 confidence ≤ confidence := rejectionBits_le confidence
  have hr : Nat.clog 2 R ≤ cap := (rejectionBits_le R).trans hR
  apply (Nat.mul_le_mul (Nat.mul_le_mul hR hc) (Nat.mul_le_mul_right m hr)).trans_eq
  ring

theorem localStep_queries {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (r confidence : ℕ) (hr : 0 < r) (s : LocalState N m H) :
    (localStep edgeAt rows r confidence s).queryCount ≤ 6 * r * Nat.clog 2 confidence := by
  unfold localStep
  cases s.status with
  | failed => simp [QueryProgram.queryCount]
  | finished p => simp [QueryProgram.queryCount]
  | running =>
    have h := (QueryProgram.fromBits G (safePredictionProgram s.known confidence)).bind_queries_le
      (localAfterPrediction edgeAt rows r confidence s) (6 * r * Nat.clog 2 confidence) (by
        intro predicted
        unfold localAfterPrediction
        cases predicted with
        | none => simp [QueryProgram.queryCount]
        | some p =>
          dsimp
          split_ifs
          · exact (QueryProgram.map_queries_le _ _).trans (subsetTestProgram_queries _ _ _ _ _ _)
          · split
            · simp [QueryProgram.queryCount]
            · apply (QueryProgram.map_queries_le _ _).trans
              apply (subsetTestProgram_queries _ _ _ _ _ _).trans
              exact Nat.mul_le_mul_right _ (by omega : 4 ≤ 6 * r))
    simpa [QueryProgram.fromBits_queries] using h

def localStepBitBound (N m r confidence : ℕ) : ℕ :=
  1048576 * confidence * N ^ 15 + 36 * r ^ 2 * confidence * m

theorem localStep_bits {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (r confidence : ℕ) (hr : 0 < r) (s : LocalState N m H) :
    (localStep edgeAt rows r confidence s).bitCount ≤ localStepBitBound N m r confidence := by
  unfold localStep
  cases s.status with
  | failed => simp [QueryProgram.bitCount]
  | finished p => simp [QueryProgram.bitCount]
  | running =>
    have h := (QueryProgram.fromBits G (safePredictionProgram s.known confidence)).bind_bits_le
      (localAfterPrediction edgeAt rows r confidence s) ((6 * r) ^ 2 * confidence * m) (by
        intro predicted
        unfold localAfterPrediction
        cases predicted with
        | none => simp [QueryProgram.bitCount]
        | some p =>
          dsimp
          split_ifs
          · exact (QueryProgram.map_bits_le _ _).trans (subsetTestProgram_bits_coarse _ _ _ _ _ _ _ le_rfl)
          · split
            · simp [QueryProgram.bitCount]
            · exact (QueryProgram.map_bits_le _ _).trans
                (subsetTestProgram_bits_coarse _ _ _ _ _ _ _ (by omega : 4 ≤ 6 * r)))
    rw [QueryProgram.fromBits_bits] at h
    have hb := safePredictionProgram_bits s.known confidence
    unfold localStepBitBound
    nlinarith

theorem localIterate_queries {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (r confidence : ℕ) (hr : 0 < r)
    (fuel : ℕ) (s : LocalState N m H) :
    (localIterate edgeAt rows r confidence fuel s).queryCount ≤
      fuel * (6 * r * Nat.clog 2 confidence) := by
  induction fuel generalizing s with
  | zero => simp [localIterate, QueryProgram.queryCount]
  | succ fuel ih =>
    rw [localIterate]
    have h := (localStep edgeAt rows r confidence s).bind_queries_le
      (localIterate edgeAt rows r confidence fuel) (fuel * (6 * r * Nat.clog 2 confidence)) ih
    have hs := localStep_queries edgeAt rows r confidence hr s
    nlinarith

theorem localIterate_bits {N m H : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (r confidence : ℕ) (hr : 0 < r)
    (fuel : ℕ) (s : LocalState N m H) :
    (localIterate edgeAt rows r confidence fuel s).bitCount ≤
      fuel * localStepBitBound N m r confidence := by
  induction fuel generalizing s with
  | zero => simp [localIterate, QueryProgram.bitCount]
  | succ fuel ih =>
    rw [localIterate]
    have h := (localStep edgeAt rows r confidence s).bind_bits_le
      (localIterate edgeAt rows r confidence fuel) (fuel * localStepBitBound N m r confidence) ih
    have hs := localStep_bits edgeAt rows r confidence hr s
    nlinarith

theorem localLearnerProgram_queries {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (r confidence H : ℕ) (hr : 0 < r)
    (Q : Finset (Fin N × Fin N)) :
    (localLearnerProgram edgeAt rows r confidence H Q).queryCount ≤
      (N + H + 1) * (6 * r * Nat.clog 2 confidence) :=
  (QueryProgram.map_queries_le _ _).trans (localIterate_queries _ _ _ _ hr _ _)

theorem localLearnerProgram_bits {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (rows : Fin N → Finset (Fin m)) (r confidence H : ℕ) (hr : 0 < r)
    (Q : Finset (Fin N × Fin N)) :
    (localLearnerProgram edgeAt rows r confidence H Q).bitCount ≤
      (N + H + 1) * localStepBitBound N m r confidence :=
  (QueryProgram.map_bits_le _ _).trans (localIterate_bits _ _ _ _ hr _ _)

end GeneralizedSorting
