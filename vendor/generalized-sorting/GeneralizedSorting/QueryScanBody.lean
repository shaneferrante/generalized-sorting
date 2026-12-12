import GeneralizedSorting.QueryBlockRename
import GeneralizedSorting.MachineTestEndpoints

namespace GeneralizedSorting.QueryRAM

def testEdgeRegisters (i : Fin 24) : Fin 32 := i.castAdd 8

theorem testEdgeRegisters_injective : Function.Injective testEdgeRegisters := by
  intro i j hij
  apply Fin.ext
  exact congrArg (fun k : Fin 32 => k.val) hij

def testEdge32 : Block 32 := testEdgeBlock.rename testEdgeRegisters

theorem testEdge32_exec {N : ℕ} (G : Input N) (q : Query G) (oracle : Query G → Bool)
    (prediction : PairPrediction N) (Q : Finset (Fin N × Fin N)) (s : Machine.Store 32)
    (h6 : s 6 = RandomRAM.predictionData prediction)
    (h8 : s 8 = Machine.columnsData (Machine.directedColumns Q))
    (h13 : s 13 = Machine.Data.unary q.tail.val) (h14 : s 14 = Machine.Data.unary q.head.val)
    (h23 : s 23 = Machine.Data.unary N)
    (hz : s 20 = .nil ∧ s 21 = .nil ∧ s 22 = .nil) (tape : ℕ → Fin 2) (offset queries : ℕ) :
    ∃ out cost, BlockExec G oracle tape 20 21 22 testEdge32 s offset queries out offset (queries + 1) cost ∧
      out 8 = Machine.columnsData (Machine.directedColumns (insert (answerArc q (oracle q)) Q)) ∧
      out 7 = Machine.Data.bit (decide (oracle q ≠ prediction q.tail q.head)) ∧
      out 13 = s 13 ∧ out 14 = s 14 ∧ out 6 = s 6 ∧ cost ≤ testEdgeBudget N := by
  obtain ⟨small, cost, he, ho, hm, hu, hv, hpred, hc⟩ := testEdgeBlock_exec G q oracle prediction Q
    (s ∘ testEdgeRegisters) h6 h8 h13 h14 h23 hz tape offset queries
  obtain ⟨out, hout, hp⟩ := he.rename testEdgeRegisters testEdgeRegisters_injective s rfl
  exact ⟨out, cost, hout, (congrFun hp 8).trans ho, (congrFun hp 7).trans hm,
    (congrFun hp 13).trans hu, (congrFun hp 14).trans hv, (congrFun hp 6).trans hpred, hc⟩

def scanStopBlock : Block 32 := .branch 7 (.base (.pure .skip)) (.base (.pure (.op (.clear 24))))

theorem scanStopBlock_exec {N : ℕ} (G : Input N) (oracle : Query G → Bool) (b : Bool)
    (s : Machine.Store 32) (h7 : s 7 = Machine.Data.bit b)
    (tape : ℕ → Fin 2) (offset queries : ℕ) :
    ∃ out, BlockExec G oracle tape 20 21 22 scanStopBlock s offset queries out offset queries 2 ∧
      out 24 = if b then .nil else s 24 := by
  cases b with
  | false => exact ⟨s, BlockExec.branch_nil h7 (BlockExec.base (RandomRAM.BlockExec.pure (Machine.Exec.skip s) _)), rfl⟩
  | true => exact ⟨_, BlockExec.branch_pair h7
      (BlockExec.base (RandomRAM.BlockExec.pure (Machine.Exec.op (.clear 24) s) _)), rfl⟩

def scanExtractCode : Machine.Code 32 := .seq (.op (.left 26 24)) (.op (.right 24 24))

theorem scanExtractCode_exec {m : ℕ} (i : Fin m) (rest : List (Fin m)) (s : Machine.Store 32)
    (h24 : s 24 = Machine.Data.list ((i :: rest).map (fun j => Machine.Data.unary j.val))) :
    ∃ out, Machine.Exec scanExtractCode s out 3 ∧ out 26 = Machine.Data.unary i.val ∧
      out 24 = Machine.Data.list (rest.map (fun j => Machine.Data.unary j.val)) := by
  let a := (Machine.Op.left (26 : Fin 32) 24).apply s
  let out := (Machine.Op.right (24 : Fin 32) 24).apply a
  refine ⟨out, Machine.Exec.seq (Machine.Exec.op (.left 26 24) s) (Machine.Exec.op (.right 24 24) a), ?_, ?_⟩
  · simp [out, a, Machine.Op.apply, h24, Machine.Data.list, Machine.Data.left]
  · simp [out, a, Machine.Op.apply, h24, Machine.Data.list, Machine.Data.right]

def scanBodyBlock : Block 32 := .seq (.base (.pure scanExtractCode))
  (.seq (.base (.pure Machine.testEndpointCode)) (.seq testEdge32 scanStopBlock))

theorem scanBodyBlock_exec {N m : ℕ} (G : Input N) (edgeAt : Fin m → Query G) (i : Fin m)
    (rest : List (Fin m)) (oracle : Query G → Bool) (prediction : PairPrediction N)
    (Q : Finset (Fin N × Fin N)) (s : Machine.Store 32)
    (h6 : s 6 = RandomRAM.predictionData prediction)
    (h8 : s 8 = Machine.columnsData (Machine.directedColumns Q))
    (h23 : s 23 = Machine.Data.unary N)
    (h24 : s 24 = Machine.Data.list ((i :: rest).map (fun j => Machine.Data.unary j.val)))
    (h25 : s 25 = Machine.queryTableData edgeAt)
    (hz : s 20 = .nil ∧ s 21 = .nil ∧ s 22 = .nil) (tape : ℕ → Fin 2) (offset queries : ℕ) :
    ∃ out cost, BlockExec G oracle tape 20 21 22 scanBodyBlock s offset queries out offset (queries + 1) cost ∧
      out 8 = Machine.columnsData (Machine.directedColumns (insert (answerArc (edgeAt i) (oracle (edgeAt i))) Q)) ∧
      out 7 = Machine.Data.bit (decide (oracle (edgeAt i) ≠ prediction (edgeAt i).tail (edgeAt i).head)) ∧
      out 26 = Machine.Data.unary i.val ∧
      out 24 = (if oracle (edgeAt i) = prediction (edgeAt i).tail (edgeAt i).head
        then Machine.Data.list (rest.map (fun j => Machine.Data.unary j.val)) else .nil) ∧
      out 6 = s 6 ∧ cost ≤ testEdgeBudget N + 4 * m + 19 := by
  obtain ⟨a, ha, ha26, ha24⟩ := scanExtractCode_exec i rest s h24
  obtain ⟨b, hb, hb13, hb14⟩ := Machine.testEndpointCode_exec edgeAt i a
    ((ha.frame 25 (by decide)).trans h25) ha26
  have hb6 := (hb.frame 6 (by decide)).trans ((ha.frame 6 (by decide)).trans h6)
  have hb8 := (hb.frame 8 (by decide)).trans ((ha.frame 8 (by decide)).trans h8)
  have hb23 := (hb.frame 23 (by decide)).trans ((ha.frame 23 (by decide)).trans h23)
  have hbz : b 20 = .nil ∧ b 21 = .nil ∧ b 22 = .nil :=
    ⟨(hb.frame 20 (by decide)).trans ((ha.frame 20 (by decide)).trans hz.1),
      (hb.frame 21 (by decide)).trans ((ha.frame 21 (by decide)).trans hz.2.1),
      (hb.frame 22 (by decide)).trans ((ha.frame 22 (by decide)).trans hz.2.2)⟩
  obtain ⟨c, cc, hc, hc8, hc7, _, _, hc6, hcc⟩ := testEdge32_exec G (edgeAt i) oracle prediction Q b
    hb6 hb8 hb13 hb14 hb23 hbz tape offset queries
  obtain ⟨out, ho, ho24⟩ := scanStopBlock_exec G oracle _ c hc7 tape offset (queries + 1)
  refine ⟨out, 1 + 3 + (1 + (4 * i.val + 11) + (1 + cc + 2)),
    BlockExec.seq (BlockExec.base (RandomRAM.BlockExec.pure ha _))
      (BlockExec.seq (BlockExec.base (RandomRAM.BlockExec.pure hb _)) (BlockExec.seq hc ho)),
    (ho.frame 8 (by decide)).trans hc8, (ho.frame 7 (by decide)).trans hc7, ?_, ?_, ?_, by omega⟩
  · exact (ho.frame 26 (by decide)).trans ((hc.frame 26 (by decide)).trans ((hb.frame 26 (by decide)).trans ha26))
  · have hh := (hc.frame 24 (by decide)).trans ((hb.frame 24 (by decide)).trans ha24)
    rw [ho24, hh]
    split_ifs <;> simp_all
  · exact (ho.frame 6 (by decide)).trans (hc6.trans ((hb.frame 6 (by decide)).trans (ha.frame 6 (by decide))))

end GeneralizedSorting.QueryRAM
