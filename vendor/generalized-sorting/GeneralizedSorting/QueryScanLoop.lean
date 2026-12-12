import GeneralizedSorting.QueryScanBody

namespace GeneralizedSorting.QueryRAM

def scanQueryCount {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (oracle : Query G → Bool) : List (Fin m) → ℕ
  | [] => 0
  | i :: rest => 1 + if oracle (edgeAt i) = prediction i then scanQueryCount edgeAt prediction oracle rest else 0

theorem scanQueryCount_le {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (oracle : Query G → Bool) (samples : List (Fin m)) :
    scanQueryCount edgeAt prediction oracle samples ≤ samples.length := by
  induction samples with
  | nil => simp [scanQueryCount]
  | cons i rest ih => simp only [scanQueryCount, List.length_cons]; split_ifs <;> omega

theorem scanTest_run {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : Fin m → Bool) (oracle : Query G → Bool) (samples : List (Fin m))
    (Q : Finset (Fin N × Fin N)) (tape : ℕ → Fin 2) (offset : ℕ) :
    (scanTest edgeAt prediction samples Q).run oracle tape offset =
      ⟨scanOutcome edgeAt prediction oracle samples Q, offset, scanQueryCount edgeAt prediction oracle samples⟩ := by
  induction samples generalizing Q with
  | nil => rfl
  | cons i rest ih =>
    by_cases hb : oracle (edgeAt i) = prediction i
    · simp [scanTest, QueryProgram.run, scanOutcome, scanQueryCount, hb, ih, Nat.add_comm]
    · simp [scanTest, QueryProgram.run, scanOutcome, scanQueryCount, hb]

def scanLoopBlock : Block 32 := .loop 24 scanBodyBlock

theorem scanLoopBlock_exec {N m : ℕ} (G : Input N) (edgeAt : Fin m → Query G)
    (samples : List (Fin m)) (oracle : Query G → Bool) (prediction : PairPrediction N)
    (Q : Finset (Fin N × Fin N)) (s : Machine.Store 32)
    (h6 : s 6 = RandomRAM.predictionData prediction)
    (h8 : s 8 = Machine.columnsData (Machine.directedColumns Q))
    (h23 : s 23 = Machine.Data.unary N)
    (h24 : s 24 = Machine.Data.list (samples.map (fun j => Machine.Data.unary j.val)))
    (h25 : s 25 = Machine.queryTableData edgeAt)
    (hz : s 20 = .nil ∧ s 21 = .nil ∧ s 22 = .nil) (h7 : s 7 = .nil)
    (tape : ℕ → Fin 2) (offset queries : ℕ) :
    let pred := fun i => prediction (edgeAt i).tail (edgeAt i).head
    let result := scanOutcome edgeAt pred oracle samples Q
    ∃ out cost, BlockExec G oracle tape 20 21 22 scanLoopBlock s offset queries out offset
        (queries + scanQueryCount edgeAt pred oracle samples) cost ∧
      out 8 = Machine.columnsData (Machine.directedColumns result.1) ∧
      out 7 = Machine.Data.bit result.2.isSome ∧
      (∀ i, result.2 = some i → out 26 = Machine.Data.unary i.val) ∧
      cost ≤ samples.length * (testEdgeBudget N + 4 * m + 20) + 1 := by
  dsimp only
  induction samples generalizing Q s queries with
  | nil =>
    refine ⟨s, 1, ?_, h8, h7, ?_, by simp⟩
    · simpa only [scanQueryCount, Nat.add_zero] using
        (BlockExec.loop_nil (body := scanBodyBlock) h24 :
          BlockExec G oracle tape 20 21 22 (.loop 24 scanBodyBlock) s offset queries s offset queries 1)
    · intro i hi
      simp [scanOutcome] at hi
  | cons i rest ih =>
    have hpair : s 24 = .pair (Machine.Data.unary i.val)
        (Machine.Data.list (rest.map (fun j => Machine.Data.unary j.val))) := h24
    obtain ⟨mid, cb, hb, hm8, hm7, hm26, hm24, hm6, hcb⟩ :=
      scanBodyBlock_exec G edgeAt i rest oracle prediction Q s h6 h8 h23 h24 h25 hz tape offset queries
    by_cases ha : oracle (edgeAt i) = prediction (edgeAt i).tail (edgeAt i).head
    · have hzmid : mid 20 = .nil ∧ mid 21 = .nil ∧ mid 22 = .nil :=
        ⟨(hb.frame 20 (by decide)).trans hz.1, (hb.frame 21 (by decide)).trans hz.2.1,
          (hb.frame 22 (by decide)).trans hz.2.2⟩
      obtain ⟨out, ct, ht, ho8, ho7, ho26, hct⟩ := ih
        (insert (answerArc (edgeAt i) (oracle (edgeAt i))) Q) mid
        (hm6.trans h6) hm8 ((hb.frame 23 (by decide)).trans h23)
        (by simpa only [ha, if_true] using hm24) ((hb.frame 25 (by decide)).trans h25) hzmid
        (by simpa [ha] using hm7) (queries + 1)
      refine ⟨out, 1 + cb + ct, ?_, ?_, ?_, ?_, ?_⟩
      · have hh := BlockExec.loop_pair hpair hb ht
        simpa only [scanLoopBlock, scanQueryCount, ha, if_true, Nat.add_assoc] using hh
      · simpa only [scanOutcome, ha, if_true] using ho8
      · simpa only [scanOutcome, ha, if_true] using ho7
      · simpa only [scanOutcome, ha, if_true] using ho26
      · simp only [List.length_cons]
        nlinarith
    · have hmnil : mid 24 = .nil := by simpa only [ha, if_false] using hm24
      refine ⟨mid, 1 + cb + 1, ?_, ?_, ?_, ?_, ?_⟩
      · have hh := BlockExec.loop_pair hpair hb (BlockExec.loop_nil (body := scanBodyBlock) hmnil)
        simpa only [scanLoopBlock, scanQueryCount, ha, if_false, Nat.add_zero] using hh
      · simpa only [scanOutcome, ha, if_false] using hm8
      · simpa [scanOutcome, ha] using hm7
      · intro j hj
        simp only [scanOutcome, ha, if_false, Option.some.injEq] at hj
        subst j
        exact hm26
      · simp only [List.length_cons]
        nlinarith

end GeneralizedSorting.QueryRAM
