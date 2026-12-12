import GeneralizedSorting.QueryProgram

/-! A frozen-domain sampling test implemented with legal oracle queries.
Every answer is retained in public knowledge. The test stops at the first
disagreement, including when an earlier answer already implies that edge.
Caching can only reduce the comparison count proved here.
-/

namespace GeneralizedSorting

open Finset

def answerArc {N : ℕ} {G : Input N} (q : Query G) (b : Bool) : Fin N × Fin N :=
  if b then (q.tail, q.head) else (q.head, q.tail)

theorem answerArc_true {N : ℕ} {G : Input N} (q : Query G) (h : HiddenOrder G) :
    h.rank (answerArc q (q.answer h)).1 < h.rank (answerArc q (q.answer h)).2 := by
  have hne := h.rank.injective.ne q.allowed.ne
  by_cases hb : h.rank q.tail < h.rank q.head
  · simp [answerArc, Query.answer, hb]
  · have hrev : h.rank q.head < h.rank q.tail := by omega
    simpa [answerArc, Query.answer, hb] using hrev

abbrev TestOutput (N m : ℕ) := Finset (Fin N × Fin N) × Option (Fin m)

def scanTest {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G) (prediction : Fin m → Bool) :
    List (Fin m) → Finset (Fin N × Fin N) → QueryProgram G (TestOutput N m)
  | [], Q => .ret (Q, none)
  | i :: rest, Q => .ask (edgeAt i) (fun b =>
      let Q' := insert (answerArc (edgeAt i) b) Q
      if b = prediction i then scanTest edgeAt prediction rest Q' else .ret (Q', some i))

def scanOutcome {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G) (prediction : Fin m → Bool)
    (oracle : Query G → Bool) : List (Fin m) → Finset (Fin N × Fin N) → TestOutput N m
  | [], Q => (Q, none)
  | i :: rest, Q =>
      let Q' := insert (answerArc (edgeAt i) (oracle (edgeAt i))) Q
      if oracle (edgeAt i) = prediction i then scanOutcome edgeAt prediction oracle rest Q'
        else (Q', some i)

theorem scanTest_law {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (oracle : Query G → Bool) (samples : List (Fin m))
    (Q : Finset (Fin N × Fin N)) :
    (scanTest edgeAt prediction samples Q).law oracle =
      PMF.pure (scanOutcome edgeAt prediction oracle samples Q) := by
  induction samples generalizing Q with
  | nil => rfl
  | cons i rest ih =>
    simp only [scanTest, QueryProgram.law, scanOutcome]
    split_ifs
    · exact ih _
    · rfl

theorem scanOutcome_none_iff {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (oracle : Query G → Bool) (samples : List (Fin m))
    (Q : Finset (Fin N × Fin N)) :
    (scanOutcome edgeAt prediction oracle samples Q).2 = none ↔
      ∀ i ∈ samples, oracle (edgeAt i) = prediction i := by
  induction samples generalizing Q with
  | nil => simp [scanOutcome]
  | cons i rest ih =>
    by_cases hb : oracle (edgeAt i) = prediction i
    · simpa [scanOutcome, hb] using ih (insert (answerArc (edgeAt i) (oracle (edgeAt i))) Q)
    · simp [scanOutcome, hb]

theorem scanOutcome_extends {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (oracle : Query G → Bool) (samples : List (Fin m))
    (Q : Finset (Fin N × Fin N)) : Q ⊆ (scanOutcome edgeAt prediction oracle samples Q).1 := by
  induction samples generalizing Q with
  | nil => exact Subset.rfl
  | cons i rest ih =>
    simp only [scanOutcome]
    split_ifs
    · exact (subset_insert _ _).trans (ih _)
    · exact subset_insert _ _

theorem scanOutcome_sound {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (h : HiddenOrder G) (samples : List (Fin m))
    (Q : Finset (Fin N × Fin N)) (hQ : Compatible Q h.rank) :
    Compatible (scanOutcome edgeAt prediction (fun q => q.answer h) samples Q).1 h.rank := by
  induction samples generalizing Q with
  | nil => exact hQ
  | cons i rest ih =>
    have hQ' : Compatible (insert (answerArc (edgeAt i) ((edgeAt i).answer h)) Q) h.rank := by
      intro e he
      rcases mem_insert.mp he with rfl | he
      · exact answerArc_true (edgeAt i) h
      · exact hQ e he
    simp only [scanOutcome]
    split_ifs
    · exact ih _ hQ'
    · exact hQ'

theorem scanOutcome_inversion {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (oracle : Query G → Bool) (samples : List (Fin m))
    (Q : Finset (Fin N × Fin N)) (i : Fin m)
    (hi : (scanOutcome edgeAt prediction oracle samples Q).2 = some i) :
    i ∈ samples ∧ oracle (edgeAt i) ≠ prediction i ∧
      answerArc (edgeAt i) (oracle (edgeAt i)) ∈ (scanOutcome edgeAt prediction oracle samples Q).1 := by
  induction samples generalizing Q with
  | nil => simp [scanOutcome] at hi
  | cons j rest ih =>
    by_cases hb : oracle (edgeAt j) = prediction j
    · simp only [scanOutcome, hb, if_true] at hi ⊢
      obtain ⟨himem, hbad, hknown⟩ := ih _ hi
      exact ⟨List.mem_cons_of_mem _ himem, hbad, hknown⟩
    · simp only [scanOutcome, hb, if_false, Option.some.injEq] at hi
      subst i
      simp [scanOutcome, hb]

theorem scanTest_queries {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (samples : List (Fin m)) (Q : Finset (Fin N × Fin N)) :
    (scanTest edgeAt prediction samples Q).queryCount ≤ samples.length := by
  induction samples generalizing Q with
  | nil => simp [scanTest, QueryProgram.queryCount]
  | cons i rest ih =>
    simp only [scanTest, QueryProgram.queryCount, List.length_cons]
    have hfalse := ih (insert (answerArc (edgeAt i) false) Q)
    have htrue := ih (insert (answerArc (edgeAt i) true) Q)
    cases prediction i <;> simp [QueryProgram.queryCount] <;> omega

theorem scanTest_bits {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (samples : List (Fin m)) (Q : Finset (Fin N × Fin N)) :
    (scanTest edgeAt prediction samples Q).bitCount = 0 := by
  induction samples generalizing Q with
  | nil => rfl
  | cons i rest ih => simp only [scanTest, QueryProgram.bitCount]; split_ifs <;> simp [ih, QueryProgram.bitCount]

def frozenTestProgram {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (Q : Finset (Fin N × Fin N)) (R confidence : ℕ)
    (fallback : Fin m) : QueryProgram G (TestOutput N m) :=
  (QueryProgram.fromBits G (testIndicesProgram m R confidence fallback)).bind
    (fun samples => scanTest edgeAt prediction (List.ofFn samples) Q)

theorem frozenTestProgram_queries {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (Q : Finset (Fin N × Fin N)) (R confidence : ℕ)
    (fallback : Fin m) : (frozenTestProgram edgeAt prediction Q R confidence fallback).queryCount ≤
      R * Nat.clog 2 confidence := by
  have h := (QueryProgram.fromBits G (testIndicesProgram m R confidence fallback)).bind_queries_le
    (fun samples => scanTest edgeAt prediction (List.ofFn samples) Q) (R * Nat.clog 2 confidence)
    (fun samples => by simpa using scanTest_queries edgeAt prediction (List.ofFn samples) Q)
  simpa [QueryProgram.fromBits_queries] using h

def inversionIndices {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (oracle : Query G → Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun i => oracle (edgeAt i) ≠ prediction i)

def cleanTestEvent (N m : ℕ) : Finset (TestOutput N m) :=
  Finset.univ.filter (fun output => output.2 = none)

theorem frozenTestProgram_clean_probability {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (oracle : Query G → Bool) (Q : Finset (Fin N × Fin N))
    (R confidence : ℕ) (fallback : Fin m) :
    eventProbability ((frozenTestProgram edgeAt prediction Q R confidence fallback).law oracle)
      (cleanTestEvent N m) = eventProbability (testIndicesProgram m R confidence fallback).law
        (missEvent (inversionIndices edgeAt prediction oracle) (R * Nat.clog 2 confidence)) := by
  rw [frozenTestProgram, QueryProgram.law_bind, QueryProgram.fromBits_law,
    eventProbability, finiteExpect_bind]
  simp_rw [scanTest_law, finiteExpect_pure]
  apply congrArg (finiteExpect _)
  funext samples
  simp [cleanTestEvent, scanOutcome_none_iff, missEvent, inversionIndices]

theorem frozenTestProgram_miss {N m : ℕ} {G : Input N} [NeZero m] (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (oracle : Query G → Bool) (Q : Finset (Fin N × Fin N))
    (R confidence : ℕ) (fallback : Fin m) (hR : 0 < R) (hc : 0 < confidence)
    (hdensity : 2 ≤ (R : ℝ) * eventProbability (PMF.uniformOfFintype (Fin m))
      (inversionIndices edgeAt prediction oracle)) :
    eventProbability ((frozenTestProgram edgeAt prediction Q R confidence fallback).law oracle)
      (cleanTestEvent N m) ≤ (confidence : ℝ)⁻¹ := by
  rw [frozenTestProgram_clean_probability]
  exact testIndicesProgram_miss m R confidence fallback hR hc _ hdensity

theorem frozenTestProgram_bits {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (Q : Finset (Fin N × Fin N)) (R confidence : ℕ)
    (fallback : Fin m) : (frozenTestProgram edgeAt prediction Q R confidence fallback).bitCount ≤
      R * Nat.clog 2 confidence * (Nat.clog 2 R * rejectionBits m) := by
  have h := (QueryProgram.fromBits G (testIndicesProgram m R confidence fallback)).bind_bits_le
    (fun samples => scanTest edgeAt prediction (List.ofFn samples) Q) 0
    (fun samples => le_of_eq (scanTest_bits edgeAt prediction (List.ofFn samples) Q))
  simp only [QueryProgram.fromBits_bits, Nat.add_zero] at h
  exact h.trans (testIndicesProgram_bits m R confidence fallback)

theorem scanOutcome_balanced_contraction {N m : ℕ} {G : Input N}
    (edgeAt : Fin m → Query G) (prediction : PairPrediction N) (h : HiddenOrder G)
    (samples : List (Fin m)) (Q : Finset (Fin N × Fin N)) [Nonempty (Extension Q)]
    (hbal : BalancedPrediction Q prediction) (i : Fin m)
    (hi : (scanOutcome edgeAt (fun j => prediction (edgeAt j).tail (edgeAt j).head)
      (fun q => q.answer h) samples Q).2 = some i) :
    4 * extensionCount (scanOutcome edgeAt (fun j => prediction (edgeAt j).tail (edgeAt j).head)
      (fun q => q.answer h) samples Q).1 ≤ 3 * extensionCount Q := by
  obtain ⟨_, hbad, hknown⟩ := scanOutcome_inversion edgeAt
    (fun j => prediction (edgeAt j).tail (edgeAt j).head) (fun q => q.answer h) samples Q i hi
  have hsub := scanOutcome_extends edgeAt
    (fun j => prediction (edgeAt j).tail (edgeAt j).head) (fun q => q.answer h) samples Q
  have hb := hbal (edgeAt i).tail (edgeAt i).head (edgeAt i).allowed.ne
  cases hp : prediction (edgeAt i).tail (edgeAt i).head
  · have ha : (edgeAt i).answer h = true := by cases he : (edgeAt i).answer h <;> simp_all
    simp only [hp, Bool.false_eq_true, if_false] at hb
    apply extensionCount_balanced_mistake Q _ (edgeAt i).head (edgeAt i).tail (edgeAt i).allowed.ne' hb
    exact insert_subset (by simpa [answerArc, ha] using hknown) hsub
  · have ha : (edgeAt i).answer h = false := by cases he : (edgeAt i).answer h <;> simp_all
    simp only [hp, if_true] at hb
    apply extensionCount_balanced_mistake Q _ (edgeAt i).tail (edgeAt i).head (edgeAt i).allowed.ne hb
    exact insert_subset (by simpa [answerArc, ha] using hknown) hsub

end GeneralizedSorting
