import GeneralizedSorting.FrozenTest
import GeneralizedSorting.Peeling

/-! Query a public finite list of legal edges, retaining every answer. This is
used for full side expansion after an inverted center, without early stopping.
-/

namespace GeneralizedSorting

open Finset

def queryAll {N : ℕ} {G : Input N} : List (Query G) →
    Finset (Fin N × Fin N) → QueryProgram G (Finset (Fin N × Fin N))
  | [], Q => .ret Q
  | q :: rest, Q => .ask q (fun b => queryAll rest (insert (answerArc q b) Q))

def queryAllOutcome {N : ℕ} {G : Input N} (oracle : Query G → Bool) :
    List (Query G) → Finset (Fin N × Fin N) → Finset (Fin N × Fin N)
  | [], Q => Q
  | q :: rest, Q => queryAllOutcome oracle rest (insert (answerArc q (oracle q)) Q)

theorem queryAll_law {N : ℕ} {G : Input N} (oracle : Query G → Bool)
    (qs : List (Query G)) (Q : Finset (Fin N × Fin N)) :
    (queryAll qs Q).law oracle = PMF.pure (queryAllOutcome oracle qs Q) := by
  induction qs generalizing Q with
  | nil => rfl
  | cons q rest ih => exact ih _

theorem queryAll_queries {N : ℕ} {G : Input N}
    (qs : List (Query G)) (Q : Finset (Fin N × Fin N)) :
    (queryAll qs Q).queryCount = qs.length := by
  induction qs generalizing Q with
  | nil => rfl
  | cons q rest ih => simp [queryAll, QueryProgram.queryCount, ih, Nat.add_comm]

theorem queryAll_bits {N : ℕ} {G : Input N}
    (qs : List (Query G)) (Q : Finset (Fin N × Fin N)) :
    (queryAll qs Q).bitCount = 0 := by
  induction qs generalizing Q with
  | nil => rfl
  | cons q rest ih => simp [queryAll, QueryProgram.bitCount, ih]

theorem queryAllOutcome_extends {N : ℕ} {G : Input N} (oracle : Query G → Bool)
    (qs : List (Query G)) (Q : Finset (Fin N × Fin N)) :
    Q ⊆ queryAllOutcome oracle qs Q := by
  induction qs generalizing Q with
  | nil => exact Subset.rfl
  | cons q rest ih => exact (subset_insert _ _).trans (ih _)

theorem queryAllOutcome_sound {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (qs : List (Query G)) (Q : Finset (Fin N × Fin N)) (hQ : Compatible Q h.rank) :
    Compatible (queryAllOutcome (fun q => q.answer h) qs Q) h.rank := by
  induction qs generalizing Q with
  | nil => exact hQ
  | cons q rest ih =>
    apply ih
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact answerArc_true q h
    · exact hQ e he

theorem queryAllOutcome_contains {N : ℕ} {G : Input N} (oracle : Query G → Bool)
    (qs : List (Query G)) (Q : Finset (Fin N × Fin N)) (q : Query G) (hq : q ∈ qs) :
    answerArc q (oracle q) ∈ queryAllOutcome oracle qs Q := by
  induction qs generalizing Q with
  | nil => simp at hq
  | cons a rest ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · exact queryAllOutcome_extends oracle rest _ (mem_insert_self _ _)
    · exact ih _ hq

theorem allPairs_nodup (N : ℕ) : (allPairs N).Nodup := by
  rw [allPairs, List.nodup_flatMap]
  constructor
  · intro u _
    exact (List.nodup_finRange N).map (by intro a b h; exact (Prod.mk.inj h).2)
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    apply List.disjoint_left.mpr
    intro e he hf
    obtain ⟨a, _, ha⟩ := List.mem_map.mp he
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hf
    have heq := congrArg Prod.fst (ha.trans hb.symm)
    simp at heq
    omega

def arcList {N : ℕ} (P : Finset (Fin N × Fin N)) :=
  (allPairs N).filter (fun e => decide (e ∈ P))

@[simp] theorem mem_arcList {N : ℕ} (P : Finset (Fin N × Fin N)) (e : Fin N × Fin N) :
    e ∈ arcList P ↔ e ∈ P := by simp [arcList]

theorem arcList_length {N : ℕ} (P : Finset (Fin N × Fin N)) : (arcList P).length = P.card := by
  have heq : (arcList P).toFinset = P := by ext e; simp
  exact (List.toFinset_card_of_nodup ((allPairs_nodup N).filter _)).symm.trans (congrArg Finset.card heq)

def arcQueries {N : ℕ} {G : Input N} (P : Finset (Fin N × Fin N))
    (legal : ∀ e ∈ P, G.Adj e.1 e.2) : List (Query G) :=
  (arcList P).attach.map (fun e => ⟨e.val.1, e.val.2, legal e.val ((mem_arcList P e.val).mp e.property)⟩)

theorem arcQueries_length {N : ℕ} {G : Input N} (P : Finset (Fin N × Fin N))
    (legal : ∀ e ∈ P, G.Adj e.1 e.2) : (arcQueries P legal).length = P.card := by
  simp [arcQueries, arcList_length]

theorem arcQueries_contains {N : ℕ} {G : Input N} (P : Finset (Fin N × Fin N))
    (legal : ∀ e ∈ P, G.Adj e.1 e.2) (e : Fin N × Fin N) (he : e ∈ P) :
    ∃ q ∈ arcQueries P legal, q.tail = e.1 ∧ q.head = e.2 := by
  let x : {a // a ∈ arcList P} := ⟨e, (mem_arcList P e).mpr he⟩
  refine ⟨⟨e.1, e.2, legal e he⟩, ?_, rfl, rfl⟩
  exact List.mem_map.mpr ⟨x, List.mem_attach _ _, rfl⟩

theorem queryAllOutcome_arc_answers {N : ℕ} {G : Input N} (h : HiddenOrder G)
    (P : Finset (Fin N × Fin N)) (legal : ∀ e ∈ P, G.Adj e.1 e.2)
    (Q : Finset (Fin N × Fin N)) (hQ : Compatible Q h.rank)
    (e : Fin N × Fin N) (he : e ∈ P) :
    e ∈ queryAllOutcome (fun q => q.answer h) (arcQueries P legal) Q ↔ h.Before e.1 e.2 := by
  constructor
  · exact fun hm => queryAllOutcome_sound h _ Q hQ e hm
  · intro hb
    obtain ⟨q, hq, ht, hh⟩ := arcQueries_contains P legal e he
    have ha : q.answer h = true := (q.answer_spec h).mpr (by simpa [ht, hh] using hb)
    have hk := queryAllOutcome_contains (fun q => q.answer h) (arcQueries P legal) Q q hq
    simpa [answerArc, ha, ht, hh] using hk

end GeneralizedSorting
