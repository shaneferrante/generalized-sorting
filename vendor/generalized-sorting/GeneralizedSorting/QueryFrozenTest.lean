import GeneralizedSorting.QueryScanRun
import GeneralizedSorting.TestListSemantics

namespace GeneralizedSorting.QueryRAM

def frozenSampleRegisters : Fin 26 → Fin 58 := Fin.castLE (by decide)
theorem frozenSampleRegisters_injective : Function.Injective frozenSampleRegisters := by decide

def frozenScanRegisters (i : Fin 32) : Fin 58 := ⟨i.val + 26, by omega⟩
theorem frozenScanRegisters_injective : Function.Injective frozenScanRegisters := by
  intro i j hij
  apply Fin.ext
  have hh := congrArg Fin.val hij
  dsimp [frozenScanRegisters] at hh
  omega

def frozenSetupCode : Machine.Code 58 := .seq (.op (.copy 50 16))
  (.seq (.op (.clear 46)) (.seq (.op (.clear 47)) (.op (.clear 48))))

/-- Both banks share one heap; only the produced list pointer is copied.
Inputs: m19,R20,confidence21,fallback22,prediction32,Q34,N49,edge table51.
Outputs: Q34, disagreement33, original edge-table index52 when found. -/
def frozenBlock : Block 58 := .seq (.base (RandomRAM.testListBlock.rename frozenSampleRegisters))
  (.seq (.base (.pure frozenSetupCode)) (scanBlock.rename frozenScanRegisters))

def frozenBudget (N m R confidence : ℕ) : ℕ := RandomRAM.testListBudget m R confidence +
  scanBudget N m (Machine.testSampleCount R confidence) + 9

theorem frozenSample_frame {tape : ℕ → Fin 2} {s out : Machine.Store 58} {oa ob cost : ℕ}
    (he : RandomRAM.BlockExec tape (RandomRAM.testListBlock.rename frozenSampleRegisters) s oa out ob cost)
    (i : Fin 58) (hi : 26 ≤ i.val) : out i = s i := by
  apply he.frame
  rw [RandomRAM.Block.rename_writes]
  intro hm
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
  have hh := congrArg Fin.val hj
  dsimp [frozenSampleRegisters] at hh
  omega

theorem frozenBlock_exec {N m : ℕ} (G : Input N) (edgeAt : Fin m → Query G)
    (oracle : Query G → Bool) (prediction : PairPrediction N) (Q : Finset (Fin N × Fin N))
    (R confidence : ℕ) (fallback : Fin m) (s : Machine.Store 58)
    (h19 : s 19 = Machine.Data.unary m) (h20 : s 20 = Machine.Data.unary R)
    (h21 : s 21 = Machine.Data.unary confidence) (h22 : s 22 = Machine.Data.unary fallback.val)
    (h32 : s 32 = RandomRAM.predictionData prediction)
    (h34 : s 34 = Machine.columnsData (Machine.directedColumns Q))
    (h49 : s 49 = Machine.Data.unary N) (h51 : s 51 = Machine.queryTableData edgeAt)
    (tape : ℕ → Fin 2) (offset queries : ℕ) :
    let samples := ((RandomRAM.testListProgram m R confidence fallback).run tape offset).1
    let pred := fun i => prediction (edgeAt i).tail (edgeAt i).head
    let result := scanOutcome edgeAt pred oracle samples Q
    ∃ out cost, BlockExec G oracle tape 46 47 48 frozenBlock s offset queries out
        (offset + Machine.testSampleBits m R confidence)
        (queries + scanQueryCount edgeAt pred oracle samples) cost ∧
      out 34 = Machine.columnsData (Machine.directedColumns result.1) ∧
      out 33 = Machine.Data.bit result.2.isSome ∧
      (∀ i, result.2 = some i → out 52 = Machine.Data.unary i.val) ∧
      cost ≤ frozenBudget N m R confidence := by
  let samples := ((RandomRAM.testListProgram m R confidence fallback).run tape offset).1
  obtain ⟨small, ca, ha, hca, ha16⟩ := RandomRAM.testListBlock_exec m R confidence fallback
    (s ∘ frozenSampleRegisters) h19 h20 h21 h22 tape offset
  obtain ⟨mid, hm, hp⟩ := ha.rename frozenSampleRegisters frozenSampleRegisters_injective s rfl
  have hm16 : mid 16 = Machine.Data.list (samples.map (fun i => Machine.Data.unary i.val)) := by
    simpa only [samples, RandomRAM.testListProgram_run] using (congrFun hp 16).trans ha16
  let a := (Machine.Op.copy (50 : Fin 58) 16).apply mid
  let b := (Machine.Op.clear (46 : Fin 58)).apply a
  let c := (Machine.Op.clear (47 : Fin 58)).apply b
  let d := (Machine.Op.clear (48 : Fin 58)).apply c
  have hd : Machine.Exec frozenSetupCode mid d 7 :=
    Machine.Exec.seq (Machine.Exec.op (.copy 50 16) mid) (Machine.Exec.seq (Machine.Exec.op (.clear 46) a)
      (Machine.Exec.seq (Machine.Exec.op (.clear 47) b) (Machine.Exec.op (.clear 48) c)))
  have hd32 : d 32 = RandomRAM.predictionData prediction :=
    (hd.frame 32 (by decide)).trans ((frozenSample_frame hm 32 (by decide)).trans h32)
  have hd34 : d 34 = Machine.columnsData (Machine.directedColumns Q) :=
    (hd.frame 34 (by decide)).trans ((frozenSample_frame hm 34 (by decide)).trans h34)
  have hd49 : d 49 = Machine.Data.unary N :=
    (hd.frame 49 (by decide)).trans ((frozenSample_frame hm 49 (by decide)).trans h49)
  have hd51 : d 51 = Machine.queryTableData edgeAt :=
    (hd.frame 51 (by decide)).trans ((frozenSample_frame hm 51 (by decide)).trans h51)
  have hd50 : d 50 = Machine.Data.list (samples.map (fun i => Machine.Data.unary i.val)) := by
    simpa [d, c, b, a, Machine.Op.apply] using hm16
  obtain ⟨outSmall, cb, hb, ho8, ho7, ho26, hcb⟩ := scanBlock_exec G edgeAt samples oracle prediction Q
    (d ∘ frozenScanRegisters) hd32 hd34 hd49 hd50 hd51
    (by simp [d, c, b, a, Machine.Op.apply, frozenScanRegisters]) tape
    (offset + Machine.testSampleBits m R confidence) queries
  obtain ⟨out, he, hep⟩ := hb.rename frozenScanRegisters frozenScanRegisters_injective d rfl
  refine ⟨out, ca + cb + 9, ?_, (congrFun hep 8).trans ho8,
    (congrFun hep 7).trans ho7, ?_, ?_⟩
  · have hh := BlockExec.seq (BlockExec.base hm)
      (BlockExec.seq (BlockExec.base (RandomRAM.BlockExec.pure hd _)) he)
    convert hh using 1
    omega
  · intro i hi
    exact (congrFun hep 26).trans (ho26 i hi)
  · have hlen := RandomRAM.testListProgram_length m R confidence fallback tape offset
    dsimp [samples] at hcb
    rw [hlen] at hcb
    dsimp only [frozenBudget]
    omega

def frozenPolynomial (N m R confidence : ℕ) : ℕ := RandomRAM.testListPolynomial m R confidence +
  R * confidence * (testEdgeBudget N + 4 * m + 20) + 12

theorem frozenBudget_polynomial (N m R confidence : ℕ) :
    frozenBudget N m R confidence ≤ frozenPolynomial N m R confidence := by
  have ha := RandomRAM.testListBudget_polynomial m R confidence
  have hb := Nat.mul_le_mul_right (testEdgeBudget N + 4 * m + 20) (Machine.testSampleCount_bound R confidence)
  dsimp only [frozenBudget, frozenPolynomial, scanBudget]
  omega

end GeneralizedSorting.QueryRAM
