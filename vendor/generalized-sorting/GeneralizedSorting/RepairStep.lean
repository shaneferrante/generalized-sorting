import GeneralizedSorting.RepairActions
import GeneralizedSorting.ListSampling

namespace GeneralizedSorting

open Finset

def drawAction {N : ℕ} {G : Input N} {α β : Type*} (xs : List α) (trials : ℕ)
    (action : α → QueryProgram G β) : QueryProgram G (Option β) :=
  (QueryProgram.fromBits G (sampleListProgram xs trials)).bind (fun choice =>
    match choice with
    | none => .ret none
    | some a => (action a).map some)

theorem drawAction_support {N : ℕ} {G : Input N} {α β : Type*} (xs : List α) (trials : ℕ)
    (action : α → QueryProgram G β) (oracle : Query G → Bool) (p : β → Prop)
    (ha : ∀ a ∈ xs, ∀ b ∈ (action a).law oracle |>.support, p b)
    (b : β) (hb : some b ∈ ((drawAction xs trials action).law oracle).support) : p b := by
  rw [drawAction, QueryProgram.law_bind] at hb
  obtain ⟨choice, hc, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hb
  rw [QueryProgram.fromBits_law] at hc
  cases choice with
  | none => simp [QueryProgram.law] at hb
  | some a =>
    rw [QueryProgram.law_map] at hb
    obtain ⟨out, ho, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    have he' : out = b := Option.some.inj he
    exact he' ▸ ha a (sampleListProgram_support xs trials a hc) out ho

theorem drawAction_queries {N : ℕ} {G : Input N} {α β : Type*} (xs : List α) (trials : ℕ)
    (action : α → QueryProgram G β) (B : ℕ) (ha : ∀ a, (action a).queryCount ≤ B) :
    (drawAction xs trials action).queryCount ≤ B := by
  have hc := (QueryProgram.fromBits G (sampleListProgram xs trials)).bind_queries_le
    (fun choice => match choice with | none => .ret none | some a => (action a).map some) B (by
    intro choice
    cases choice with
    | none => exact Nat.zero_le _
    | some a => exact ((action a).map_queries_le some).trans (ha a))
  simpa only [QueryProgram.fromBits_queries, Nat.zero_add] using hc

theorem drawAction_bits {N : ℕ} {G : Input N} {α β : Type*} (xs : List α) (trials : ℕ)
    (action : α → QueryProgram G β) (ha : ∀ a, (action a).bitCount = 0) :
    (drawAction xs trials action).bitCount ≤ trials * rejectionBits xs.length := by
  have hc := (QueryProgram.fromBits G (sampleListProgram xs trials)).bind_bits_le
    (fun choice => match choice with | none => .ret none | some a => (action a).map some) 0 (by
    intro choice
    cases choice with
    | none => exact le_rfl
    | some a => exact ((action a).map_bits_le some).trans_eq (ha a))
  simp only [QueryProgram.fromBits_bits, Nat.add_zero] at hc
  exact hc.trans (sampleListProgram_bits xs trials)

def repairAt {N : ℕ} {G : Input N} (P : PredictedEdges G) (trials : ℕ)
    (s : RepairState N) (u : Fin N) : QueryProgram G (Option (RepairState N)) :=
  if s.remaining u = ∅ then .ret (some (repairAccept s u))
  else if repairOutside s u = [] then
    if repairPairs s u = [] then
      match repairMaximum s.known s.processed (s.remaining u) with
      | none => .ret none
      | some v => (repairMaximumAction P s u v).map some
    else drawAction (repairPairs s u) trials (fun e => repairPairAction P s u e.1 e.2)
  else drawAction (repairOutside s u) trials (repairSingleAction P s u)

def repairStep {N : ℕ} {G : Input N} (P : PredictedEdges G) (trials : ℕ)
    (s : RepairState N) : QueryProgram G (Option (RepairState N)) :=
  match repairSelect s with
  | none => .ret none
  | some u => repairAt P trials s u

theorem repairAt_support {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (trials : ℕ) (s : RepairState N) (hs : RepairInvariant P h s) (u : Fin N) (out : RepairState N)
    (ho : some out ∈ ((repairAt P trials s u).law (fun q => q.answer h)).support) :
    RepairInvariant P h out := by
  unfold repairAt at ho
  split at ho
  next hempty =>
    simp only [QueryProgram.law, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
    subst out
    exact repairAccept_invariant P h s hs u (by simp [hempty])
  next hnonempty =>
    split at ho
    next hout =>
      split at ho
      next hpairs =>
        split at ho
        next hmax => simp [QueryProgram.law] at ho
        next v hmax =>
          rw [QueryProgram.law_map] at ho
          obtain ⟨next, hn, he⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
          have he' : next = out := Option.some.inj he
          exact he' ▸ repairMaximumAction_support P h s hs u v hmax next hn
      next hpairs =>
        exact drawAction_support _ _ _ _ (RepairInvariant P h)
          (fun e _ next hn => repairPairAction_support P h s hs u e.1 e.2 next hn) out ho
    next hout =>
      exact drawAction_support _ _ _ _ (RepairInvariant P h)
        (fun v _ next hn => repairSingleAction_support P h s hs u v next hn) out ho

theorem repairStep_support {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (trials : ℕ) (s : RepairState N) (hs : RepairInvariant P h s) (out : RepairState N)
    (ho : some out ∈ ((repairStep P trials s).law (fun q => q.answer h)).support) :
    RepairInvariant P h out := by
  unfold repairStep at ho
  split at ho
  next he => simp [QueryProgram.law] at ho
  next u he => exact repairAt_support P h trials s hs u out ho

theorem repairAt_queries {N : ℕ} {G : Input N} (P : PredictedEdges G) (trials : ℕ)
    (s : RepairState N) (u : Fin N) : (repairAt P trials s u).queryCount ≤ 2 := by
  unfold repairAt
  split
  · exact Nat.zero_le _
  · split
    · split
      · split
        · exact Nat.zero_le _
        · exact ((repairMaximumAction P s u _).map_queries_le some).trans
            ((repairMaximumAction_queries P s u _).trans (by decide))
      · exact drawAction_queries _ _ _ 2 (fun e => repairPairAction_queries P s u e.1 e.2)
    · exact (drawAction_queries _ _ _ 1 (fun v => repairSingleAction_queries P s u v)).trans (by decide)

theorem repairStep_queries {N : ℕ} {G : Input N} (P : PredictedEdges G) (trials : ℕ)
    (s : RepairState N) : (repairStep P trials s).queryCount ≤ 2 := by
  unfold repairStep
  split
  · exact Nat.zero_le _
  · exact repairAt_queries P trials s _

theorem repairAt_bits {N : ℕ} {G : Input N} (P : PredictedEdges G) (trials : ℕ)
    (s : RepairState N) (u : Fin N) :
    (repairAt P trials s u).bitCount ≤ trials * rejectionBits (N ^ 2) := by
  have hp := Nat.mul_le_mul_left trials (Nat.clog_mono_right 2 (repairPairs_length s u))
  have hn : N ≤ N ^ 2 := by
    by_cases hz : N = 0
    · simp [hz]
    · have : 1 ≤ N := by omega
      nlinarith
  have ho := Nat.mul_le_mul_left trials (Nat.clog_mono_right 2 ((repairOutside_length s u).trans hn))
  unfold repairAt
  split
  · exact Nat.zero_le _
  · split
    · split
      · split
        · exact Nat.zero_le _
        · exact ((repairMaximumAction P s u _).map_bits_le some).trans
            (by rw [repairMaximumAction_bits]; exact Nat.zero_le _)
      · exact (drawAction_bits _ _ _ (fun e => repairPairAction_bits P s u e.1 e.2)).trans hp
    · exact (drawAction_bits _ _ _ (fun v => repairSingleAction_bits P s u v)).trans ho

theorem repairStep_bits {N : ℕ} {G : Input N} (P : PredictedEdges G) (trials : ℕ)
    (s : RepairState N) : (repairStep P trials s).bitCount ≤ trials * rejectionBits (N ^ 2) := by
  unfold repairStep
  split
  · exact Nat.zero_le _
  · exact repairAt_bits P trials s _

end GeneralizedSorting
