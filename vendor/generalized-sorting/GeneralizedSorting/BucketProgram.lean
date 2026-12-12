import GeneralizedSorting.ArcIndex
import GeneralizedSorting.Expansion
import GeneralizedSorting.PeelingHistory

/-! Capped bucket processing. Peeling, tests and expansions use public data;
all branches have explicit query/bit caps. The iteration cap is 2m/T+1, where
m is the initial bucket size. The extra iteration includes a final clean test.
-/

namespace GeneralizedSorting

open Finset

inductive BucketStatus where
  | running
  | failed
  | finished
  deriving Fintype, DecidableEq

structure BucketState (N : ℕ) where
  known : Finset (Fin N × Fin N)
  core : Finset (Fin N × Fin N)
  discarded : Finset (Fin N × Fin N)
  resolved : Finset (Fin N × Fin N)
  status : BucketStatus
  deriving Fintype, DecidableEq

def bucketInitial {N : ℕ} (P Q : Finset (Fin N × Fin N)) : BucketState N :=
  ⟨Q, P, ∅, ∅, .running⟩

def bucketPeel {N : ℕ} (T : ℕ) (s : BucketState N) : BucketState N :=
  let out := peel s.core T
  { s with core := out.1, discarded := s.discarded ∪ out.2 }

def bucketExpanded {N : ℕ} (s : BucketState N) (e : Fin N × Fin N)
    (out : Finset (Fin N × Fin N) × Finset (Fin N × Fin N)) : BucketState N :=
  let removed := insert e out.2
  { s with
    known := out.1
    core := s.core \ removed
    resolved := s.resolved ∪ (s.core ∩ removed) }

def bucketAfterTest {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (Du Dv : ℕ) (s : BucketState N) (out : TestOutput N entry.arcs.card) :
    QueryProgram G (BucketState N) :=
  match out.2 with
  | none => .ret { s with known := out.1, status := .finished }
  | some i =>
    let e := arcAt entry.arcs i
    if e ∈ s.core ∧ arcDegree entry.arcs e.1 ≤ Du ∧ arcDegree entry.arcs e.2 ≤ Dv then
      (expansionProgram entry s.core out.1 e.1 e.2).map (bucketExpanded s e)
    else .ret { s with known := out.1, status := .failed }

def bucketStep {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (T R confidence Du Dv : ℕ) (s : BucketState N) : QueryProgram G (BucketState N) :=
  match s.status with
  | .running =>
    let peeled := bucketPeel T s
    if peeled.core = ∅ then .ret { peeled with status := .finished }
    else (arcTest entry peeled.core peeled.known R confidence).bind (bucketAfterTest entry Du Dv peeled)
  | _ => .ret s

def bucketIterate {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (T R confidence Du Dv : ℕ) : ℕ → BucketState N → QueryProgram G (BucketState N)
  | 0, s => .ret s
  | fuel + 1, s => (bucketStep entry T R confidence Du Dv s).bind
      (bucketIterate entry T R confidence Du Dv fuel)

def bucketFinalize {N : ℕ} (s : BucketState N) : BucketState N :=
  match s.status with
  | .running => { s with status := .failed }
  | _ => s

def processBucketProgram {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (T R confidence Du Dv : ℕ) : QueryProgram G (BucketState N) :=
  (bucketIterate entry T R confidence Du Dv (2 * P.card / T + 1) (bucketInitial P Q)).map bucketFinalize

theorem bucketAfterTest_queries {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (Du Dv : ℕ) (s : BucketState N) (out : TestOutput N entry.arcs.card) :
    (bucketAfterTest entry Du Dv s out).queryCount ≤ Du + Dv := by
  unfold bucketAfterTest
  cases out.2 with
  | none => simp [QueryProgram.queryCount]
  | some i =>
    dsimp
    split_ifs with hc
    · apply (QueryProgram.map_queries_le _ _).trans
      exact (expansionProgram_queries _ _ _ _ _).trans (Nat.add_le_add hc.2.1 hc.2.2)
    · simp [QueryProgram.queryCount]

theorem bucketAfterTest_bits {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (Du Dv : ℕ) (s : BucketState N) (out : TestOutput N entry.arcs.card) :
    (bucketAfterTest entry Du Dv s out).bitCount = 0 := by
  unfold bucketAfterTest
  cases out.2 with
  | none => rfl
  | some i =>
    dsimp
    split_ifs
    · exact Nat.eq_zero_of_le_zero ((QueryProgram.map_bits_le _ _).trans_eq (expansionProgram_bits _ _ _ _ _))
    · rfl

theorem bucketStep_queries {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (T R confidence Du Dv : ℕ) (s : BucketState N) :
    (bucketStep entry T R confidence Du Dv s).queryCount ≤ R * Nat.clog 2 confidence + Du + Dv := by
  unfold bucketStep
  cases s.status with
  | failed => simp [QueryProgram.queryCount]
  | finished => simp [QueryProgram.queryCount]
  | running =>
    dsimp
    split_ifs
    · simp [QueryProgram.queryCount]
    · have hb := (arcTest entry (bucketPeel T s).core (bucketPeel T s).known R confidence).bind_queries_le
        (bucketAfterTest entry Du Dv (bucketPeel T s)) (Du + Dv) (bucketAfterTest_queries entry Du Dv _)
      have ht := subsetTestProgram_queries (entryQuery entry) (fun _ => true) (bucketPeel T s).known
        (arcIndices entry.arcs (bucketPeel T s).core) R confidence
      exact hb.trans (by dsimp [arcTest]; omega)

theorem bucketStep_bits {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (T R confidence Du Dv : ℕ) (s : BucketState N) :
    (bucketStep entry T R confidence Du Dv s).bitCount ≤ R ^ 2 * confidence * entry.arcs.card := by
  unfold bucketStep
  cases s.status with
  | failed => simp [QueryProgram.bitCount]
  | finished => simp [QueryProgram.bitCount]
  | running =>
    dsimp
    split_ifs
    · simp [QueryProgram.bitCount]
    · have hb := (arcTest entry (bucketPeel T s).core (bucketPeel T s).known R confidence).bind_bits_le
        (bucketAfterTest entry Du Dv (bucketPeel T s)) 0
        (fun out => le_of_eq (bucketAfterTest_bits entry Du Dv _ out))
      simp only [Nat.add_zero] at hb
      exact hb.trans (subsetTestProgram_bits_coarse _ _ _ _ _ _ _ le_rfl)

theorem bucketIterate_queries {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (T R confidence Du Dv fuel : ℕ) (s : BucketState N) :
    (bucketIterate entry T R confidence Du Dv fuel s).queryCount ≤
      fuel * (R * Nat.clog 2 confidence + Du + Dv) := by
  induction fuel generalizing s with
  | zero => simp [bucketIterate, QueryProgram.queryCount]
  | succ fuel ih =>
    have hb := (bucketStep entry T R confidence Du Dv s).bind_queries_le
      (bucketIterate entry T R confidence Du Dv fuel) _ ih
    have hs := bucketStep_queries entry T R confidence Du Dv s
    change (bucketStep entry T R confidence Du Dv s |>.bind _).queryCount ≤ _
    nlinarith

theorem bucketIterate_bits {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (T R confidence Du Dv fuel : ℕ) (s : BucketState N) :
    (bucketIterate entry T R confidence Du Dv fuel s).bitCount ≤
      fuel * (R ^ 2 * confidence * entry.arcs.card) := by
  induction fuel generalizing s with
  | zero => simp [bucketIterate, QueryProgram.bitCount]
  | succ fuel ih =>
    have hb := (bucketStep entry T R confidence Du Dv s).bind_bits_le
      (bucketIterate entry T R confidence Du Dv fuel) _ ih
    have hs := bucketStep_bits entry T R confidence Du Dv s
    change (bucketStep entry T R confidence Du Dv s |>.bind _).bitCount ≤ _
    nlinarith

theorem processBucketProgram_queries {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (T R confidence Du Dv : ℕ) :
    (processBucketProgram entry P Q T R confidence Du Dv).queryCount ≤
      (2 * P.card / T + 1) * (R * Nat.clog 2 confidence + Du + Dv) :=
  (QueryProgram.map_queries_le _ _).trans (bucketIterate_queries _ _ _ _ _ _ _ _)

theorem processBucketProgram_bits {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (P Q : Finset (Fin N × Fin N)) (T R confidence Du Dv : ℕ) :
    (processBucketProgram entry P Q T R confidence Du Dv).bitCount ≤
      (2 * P.card / T + 1) * (R ^ 2 * confidence * entry.arcs.card) :=
  (QueryProgram.map_bits_le _ _).trans (bucketIterate_bits _ _ _ _ _ _ _ _)

end GeneralizedSorting
