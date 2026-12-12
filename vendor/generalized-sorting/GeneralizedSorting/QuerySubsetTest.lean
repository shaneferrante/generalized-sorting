import GeneralizedSorting.MachineSubsetSetup
import GeneralizedSorting.SubsetTestSemantics

namespace GeneralizedSorting.QueryRAM

def subsetFrozenRegisters : Fin 58 → Fin 60 := Fin.castLE (by decide)
theorem subsetFrozenRegisters_injective : Function.Injective subsetFrozenRegisters := by decide

def subsetBlock : Block 60 := .seq (.base (.pure Machine.subsetSetupCode))
  (.branch 19 (.base (.pure (.op (.clear 33)))) (frozenBlock.rename subsetFrozenRegisters))

def subsetBudget (N m R confidence : ℕ) : ℕ := 19 * m + 26 + frozenPolynomial N m R confidence

theorem frozenPolynomial_mono (N R confidence a b : ℕ) (hab : a ≤ b) :
    frozenPolynomial N a R confidence ≤ frozenPolynomial N b R confidence := by
  unfold frozenPolynomial RandomRAM.testListPolynomial Machine.testParametersBudget
  gcongr

def subsetQueries {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : PairPrediction N) (oracle : Query G → Bool) (S : Finset (Fin m))
    (R confidence : ℕ) (tape : ℕ → Fin 2) (offset : ℕ) : ℕ :=
  if hs : 0 < S.card then
    scanQueryCount (fun i => edgeAt (subsetIndex S i))
      (fun i => prediction (edgeAt (subsetIndex S i)).tail (edgeAt (subsetIndex S i)).head) oracle
      ((RandomRAM.testListProgram S.card R confidence ⟨0, hs⟩).run tape offset).1
  else 0

theorem subsetQueries_le {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (prediction : PairPrediction N) (oracle : Query G → Bool) (S : Finset (Fin m))
    (R confidence : ℕ) (tape : ℕ → Fin 2) (offset : ℕ) :
    subsetQueries edgeAt prediction oracle S R confidence tape offset ≤ Machine.testSampleCount R confidence := by
  unfold subsetQueries
  split_ifs
  · exact (scanQueryCount_le _ _ _ _).trans_eq (RandomRAM.testListProgram_length _ _ _ _ _ _)
  · omega

theorem subsetBlock_exec {N m : ℕ} (G : Input N) (edgeAt : Fin m → Query G)
    (oracle : Query G → Bool) (prediction : PairPrediction N) (Q : Finset (Fin N × Fin N))
    (S : Finset (Fin m)) (R confidence : ℕ) (s : Machine.Store 60)
    (h20 : s 20 = Machine.Data.unary R) (h21 : s 21 = Machine.Data.unary confidence)
    (h32 : s 32 = RandomRAM.predictionData prediction)
    (h34 : s 34 = Machine.columnsData (Machine.directedColumns Q)) (h49 : s 49 = Machine.Data.unary N)
    (h58 : s 58 = Machine.queryTableData edgeAt) (h59 : s 59 = Machine.subsetMaskData S)
    (tape : ℕ → Fin 2) (offset queries : ℕ) :
    let result := ((subsetSpec edgeAt prediction oracle Q S R confidence).run tape offset).1
    ∃ out cost, BlockExec G oracle tape 46 47 48 subsetBlock s offset queries out
        (offset + subsetCoins S R confidence)
        (queries + subsetQueries edgeAt prediction oracle S R confidence tape offset) cost ∧
      out 34 = Machine.columnsData (Machine.directedColumns result.1) ∧
      out 33 = Machine.Data.bit result.2 ∧ cost ≤ subsetBudget N m R confidence := by
  obtain ⟨mid, cs, hs, hcs, hm19, hm22, hm51⟩ := Machine.subsetSetupCode_exec edgeAt S s h58 h59
  have hm20 := (hs.frame 20 (by decide)).trans h20
  have hm21 := (hs.frame 21 (by decide)).trans h21
  have hm32 := (hs.frame 32 (by decide)).trans h32
  have hm34 := (hs.frame 34 (by decide)).trans h34
  have hm49 := (hs.frame 49 (by decide)).trans h49
  by_cases hS : 0 < S.card
  · obtain ⟨small, cf, hf, ho34, ho33, _, hcf⟩ := frozenBlock_exec G (fun i => edgeAt (subsetIndex S i))
      oracle prediction Q R confidence ⟨0, hS⟩ (mid ∘ subsetFrozenRegisters)
      hm19 hm20 hm21 hm22 hm32 hm34 hm49 hm51 tape offset queries
    obtain ⟨out, he, hp⟩ := hf.rename subsetFrozenRegisters subsetFrozenRegisters_injective mid rfl
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hS)
    have hpair : mid 19 = .pair .nil (Machine.Data.unary k) := by rw [hm19, hk]; rfl
    have hpoly := hcf.trans ((frozenBudget_polynomial N S.card R confidence).trans
      (frozenPolynomial_mono N R confidence S.card m (by simpa using S.card_le_univ)))
    refine ⟨out, cs + cf + 2, ?_, ?_, ?_, by dsimp only [subsetBudget]; omega⟩
    · have hh := BlockExec.seq (G := G) (oracle := oracle) (tape := tape)
        (c := (46 : Fin 60)) (x := 47) (y := 48) (qa := queries)
        (BlockExec.base (RandomRAM.BlockExec.pure hs offset))
        (BlockExec.branch_pair (a := .base (.pure (.op (.clear 33)))) hpair he)
      simpa only [subsetBlock, subsetCoins, subsetQueries, dif_pos hS, if_pos hS, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm, Nat.reduceAdd] using hh
    · simpa only [subsetSpec, dif_pos hS, BitProgram.run_map, frozenSpec_run, testSummary] using (congrFun hp 34).trans ho34
    · simpa only [subsetSpec, dif_pos hS, BitProgram.run_map, frozenSpec_run, testSummary] using (congrFun hp 33).trans ho33
  · have hzero : S.card = 0 := by omega
    let out := (Machine.Op.clear (33 : Fin 60)).apply mid
    refine ⟨out, cs + 3, ?_, ?_, ?_, by dsimp only [subsetBudget]; omega⟩
    · have hh := BlockExec.seq (G := G) (oracle := oracle) (tape := tape)
        (c := (46 : Fin 60)) (x := 47) (y := 48) (qa := queries)
        (BlockExec.base (RandomRAM.BlockExec.pure hs offset))
        (BlockExec.branch_nil (b := frozenBlock.rename subsetFrozenRegisters)
          (hm19.trans (by rw [hzero]; rfl))
          (BlockExec.base (RandomRAM.BlockExec.pure (Machine.Exec.op (.clear 33) mid) offset)))
      simpa only [subsetBlock, subsetCoins, subsetQueries, dif_neg hS, if_neg hS, Nat.add_zero,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.reduceAdd] using hh
    · simpa [subsetSpec, hS, BitProgram.run, out, Machine.Op.apply] using hm34
    · simp [subsetSpec, hS, BitProgram.run, out, Machine.Op.apply, Machine.Data.bit]

end GeneralizedSorting.QueryRAM
