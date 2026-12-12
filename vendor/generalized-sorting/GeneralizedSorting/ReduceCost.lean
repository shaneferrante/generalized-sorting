import GeneralizedSorting.ReduceAccuracy

namespace GeneralizedSorting

theorem QueryProgram.bind_queries_real {N : ℕ} {G : Input N} {α β : Type*}
    (p : QueryProgram G α) (f : α → QueryProgram G β) (B : ℝ)
    (hf : ∀ a, ((f a).queryCount : ℝ) ≤ B) :
    ((p.bind f).queryCount : ℝ) ≤ (p.queryCount : ℝ) + B := by
  induction p with
  | ret a => simpa [bind, queryCount] using hf a
  | flip branch ih =>
    simp only [bind, queryCount, Nat.cast_max]
    exact max_le ((ih 0).trans (add_le_add_right (le_max_left _ _) B))
      ((ih 1).trans (add_le_add_right (le_max_right _ _) B))
  | ask q branch ih =>
    simp only [bind, queryCount, Nat.cast_add, Nat.cast_one, Nat.cast_max]
    have hb := max_le ((ih false).trans (add_le_add_right (le_max_left
      ((branch false).queryCount : ℝ) ((branch true).queryCount : ℝ)) B))
      ((ih true).trans (add_le_add_right (le_max_right
        ((branch false).queryCount : ℝ) ((branch true).queryCount : ℝ)) B))
    linarith

theorem reduceAfterLearner_queries {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (C : ℕ) (s : LocalState N entry.arcs.card (localMistakeCap N))
    (hn : 0 < N) (hm : 0 < entry.arcs.card) :
    ((reduceAfterLearner entry ((N + 1) ^ C) s).queryCount : ℝ) ≤
      (2 ^ 24 + 48) * (2 * C + 7) * ((N : ℝ) ^ 3 / entry.arcs.card) *
        (Nat.clog 2 (N + 1) : ℝ) ^ 2 := by
  unfold reduceAfterLearner
  cases s.status with
  | running => simp only [QueryProgram.queryCount, Nat.cast_zero]; positivity
  | failed => simp only [QueryProgram.queryCount, Nat.cast_zero]; positivity
  | finished p =>
    have hmap : (((allBucketsProgram (relabelled entry p) ((N + 1) ^ C) s.known).map
        (reduceAssemble (relabelled entry p))).queryCount : ℝ) ≤
        ((allBucketsProgram (relabelled entry p) ((N + 1) ^ C) s.known).queryCount : ℝ) := by
      exact_mod_cast QueryProgram.map_queries_le _ _
    have hq := allBucketsProgram_queries_simple (relabelled entry p) C s.known hn
      (by simpa [relabelled_card] using hm)
    exact hmap.trans (by simpa [relabelled_card] using hq)

def reduceQueryConstant (C : ℕ) : ℕ :=
  60 * (C + 6) * (2 ^ 25 + 1) + (2 ^ 24 + 48) * (2 * C + 7)

theorem reduceProgram_queries {N : ℕ} {G : Input N} (entry : PredictedEdges G)
    (C : ℕ) (Q : Finset (Fin N × Fin N)) (hn : 0 < N) (hm : 0 < entry.arcs.card) :
    ((reduceProgram entry ((N + 1) ^ C) Q).queryCount : ℝ) ≤
      (reduceQueryConstant C : ℝ) * ((N : ℝ) ^ 3 / entry.arcs.card) *
        (Nat.clog 2 (N + 1) : ℝ) ^ 2 := by
  have hb := QueryProgram.bind_queries_real
    (graphPredictProgram entry (learnerParameter N entry.arcs.card) ((N + 1) ^ C) Q)
    (reduceAfterLearner entry ((N + 1) ^ C)) _ (fun s => reduceAfterLearner_queries entry C s hn hm)
  have hq := graphPredictProgram_round_queries entry Q C hn hm
  change ((QueryProgram.bind _ _).queryCount : ℝ) ≤ _
  apply hb.trans
  apply (add_le_add_right hq _).trans_eq
  simp only [reduceQueryConstant, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

end GeneralizedSorting
