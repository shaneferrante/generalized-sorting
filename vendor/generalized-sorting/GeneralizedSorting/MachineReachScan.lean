import GeneralizedSorting.MachineSourceSemantics
import GeneralizedSorting.MachineWrite

namespace GeneralizedSorting.Machine

/-- One simultaneous reachability round over explicit columns. -/
def reachScan (mask : List Bool) : List (List Bool) → List Bool → List Bool → List Bool
  | [], _, _ => []
  | col :: cols, active, seen =>
    (seen.headD false || (active.headD false && !noOverlap mask col)) ::
      reachScan mask cols active.tail seen.tail

def reachOverlapRegisters : Fin 5 → Fin 12 := ![6, 5, 7, 8, 9]
def reachReverseRegisters : Fin 5 → Fin 12 := ![0, 11, 1, 4, 9]
theorem reachOverlapRegisters_injective : Function.Injective reachOverlapRegisters := by decide
theorem reachReverseRegisters_injective : Function.Injective reachReverseRegisters := by decide

/-- Registers 7=noOverlap, 8=old membership, 9=allowed membership, 10=nil. -/
def reachCombine : Code 12 := .branch 8
  (.branch 9 (.op (.clear 7)) (.branch 7 (.op (.pair 7 10 10)) (.op (.clear 7))))
  (.op (.pair 7 10 10))

def reachColumn : Code 12 := .seq (.op (.left 5 0)) (.seq (.op (.copy 6 1))
  (.seq (noOverlapCode.rename reachOverlapRegisters) (.seq (.op (.left 8 3))
    (.seq (.op (.left 9 2)) reachCombine))))

def reachScanBody : Code 12 := .seq reachColumn (.seq (.op (.pair 4 7 4))
  (.seq (.op (.right 0 0)) (.seq (.op (.right 2 2)) (.op (.right 3 3)))))
def reachScanLoop : Code 12 := .loop 0 reachScanBody

/-- Inputs: columns0, original S mask1, A mask2. Result: new mask11.
Original S is preserved and used for every column test. -/
def reachStepCode : Code 12 := .seq (.op (.clear 4)) (.seq (.op (.clear 10))
  (.seq (.op (.copy 3 1)) (.seq reachScanLoop
    (.seq (.op (.clear 11)) (restoreLoop.rename reachReverseRegisters)))))

theorem reachCombine_exec (seen active clear : Bool) (s : Store 12)
    (h7 : s 7 = Data.bit clear) (h8 : s 8 = Data.bit seen) (h9 : s 9 = Data.bit active)
    (h10 : s 10 = .nil) :
    ∃ out c, Exec reachCombine s out c ∧ c ≤ 4 ∧ out 7 = Data.bit (seen || (active && !clear)) := by
  cases seen with
  | true =>
    refine ⟨(Op.pair (7 : Fin 12) 10 10).apply s, 2, Exec.branch_pair h8 (Exec.op _ _), by omega, ?_⟩
    simp [Op.apply, h10, Data.bit]
  | false =>
    cases active with
    | false =>
      refine ⟨(Op.clear (7 : Fin 12)).apply s, 3, Exec.branch_nil h8
        (Exec.branch_nil h9 (Exec.op _ _)), by omega, ?_⟩
      simp [Op.apply, Data.bit]
    | true =>
      cases clear with
      | false =>
        refine ⟨(Op.pair (7 : Fin 12) 10 10).apply s, 4, Exec.branch_nil h8
          (Exec.branch_pair h9 (Exec.branch_nil h7 (Exec.op _ _))), by omega, ?_⟩
        simp [Op.apply, h10, Data.bit]
      | true =>
        refine ⟨(Op.clear (7 : Fin 12)).apply s, 4, Exec.branch_nil h8
          (Exec.branch_pair h9 (Exec.branch_pair h7 (Exec.op _ _))), by omega, ?_⟩
        simp [Op.apply, Data.bit]

theorem reachColumn_exec (mask col active seen : List Bool) (cols : List (List Bool)) (s : Store 12)
    (h0 : s 0 = columnsData (col :: cols)) (h1 : s 1 = Data.list (mask.map Data.bit))
    (h2 : s 2 = Data.list (active.map Data.bit)) (h3 : s 3 = Data.list (seen.map Data.bit)) (h10 : s 10 = .nil) :
    ∃ out c, Exec reachColumn s out c ∧ c ≤ 12 * mask.length + 18 ∧
      out 7 = Data.bit (seen.headD false || (active.headD false && !noOverlap mask col)) := by
  let a := (Op.left (5 : Fin 12) 0).apply s
  let b := (Op.copy (6 : Fin 12) 1).apply a
  obtain ⟨small, co, ho, hco, ho2⟩ := noOverlapCode_exec mask col (b ∘ reachOverlapRegisters)
    (by simpa [b, a, Op.apply, reachOverlapRegisters] using h1)
    (by simp [b, a, Op.apply, reachOverlapRegisters, h0, columnsData, Data.list, Data.left])
  obtain ⟨mid, hm, hp⟩ := ho.rename reachOverlapRegisters reachOverlapRegisters_injective b rfl
  have hm2 := (hm.frame 2 (by decide)).trans h2
  have hm3 := (hm.frame 3 (by decide)).trans h3
  have hm10 := (hm.frame 10 (by decide)).trans h10
  have hm7 := (congrFun hp 2).trans ho2
  let d := (Op.left (8 : Fin 12) 3).apply mid
  let e := (Op.left (9 : Fin 12) 2).apply d
  obtain ⟨out, cc, hc, hcc, hc7⟩ := reachCombine_exec (seen.headD false) (active.headD false)
    (noOverlap mask col) e (by simpa [e, d, Op.apply] using hm7)
    (by simp [e, d, Op.apply, hm3, bit_list_left]) (by simp [e, d, Op.apply, hm2, bit_list_left])
    (by simpa [e, d, Op.apply] using hm10)
  refine ⟨out, co + cc + 9, ?_, by omega, hc7⟩
  have hh := Exec.seq (Exec.op (.left 5 0) s) (Exec.seq (Exec.op (.copy 6 1) a)
    (Exec.seq hm (Exec.seq (Exec.op (.left 8 3) mid) (Exec.seq (Exec.op (.left 9 2) d) hc))))
  convert hh using 1
  omega

theorem reachScanBody_exec (mask col active seen : List Bool) (cols : List (List Bool))
    (acc : List Data) (s : Store 12)
    (h0 : s 0 = columnsData (col :: cols)) (h1 : s 1 = Data.list (mask.map Data.bit))
    (h2 : s 2 = Data.list (active.map Data.bit)) (h3 : s 3 = Data.list (seen.map Data.bit))
    (h4 : s 4 = Data.list acc) (h10 : s 10 = .nil) :
    ∃ out c, Exec reachScanBody s out c ∧ c ≤ 12 * mask.length + 26 ∧
      out 0 = columnsData cols ∧ out 2 = Data.list (active.tail.map Data.bit) ∧
      out 3 = Data.list (seen.tail.map Data.bit) ∧
      out 4 = Data.list (Data.bit (seen.headD false || (active.headD false && !noOverlap mask col)) :: acc) := by
  obtain ⟨mid, c, hm, hc, hm7⟩ := reachColumn_exec mask col active seen cols s h0 h1 h2 h3 h10
  have hm0 := (hm.frame 0 (by decide)).trans h0
  have hm2 := (hm.frame 2 (by decide)).trans h2
  have hm3 := (hm.frame 3 (by decide)).trans h3
  have hm4 := (hm.frame 4 (by decide)).trans h4
  let a := (Op.pair (4 : Fin 12) 7 4).apply mid
  let b := (Op.right (0 : Fin 12) 0).apply a
  let d := (Op.right (2 : Fin 12) 2).apply b
  let out := (Op.right (3 : Fin 12) 3).apply d
  refine ⟨out, c + 8, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · have hh := Exec.seq hm (Exec.seq (Exec.op (.pair 4 7 4) mid) (Exec.seq (Exec.op (.right 0 0) a)
      (Exec.seq (Exec.op (.right 2 2) b) (Exec.op (.right 3 3) d))))
    convert hh using 1
    omega
  · simp [out, d, b, a, Op.apply, hm0, columnsData, Data.list, Data.right]
  · simp [out, d, b, a, Op.apply, hm2, bit_list_right]
  · simp [out, d, b, a, Op.apply, hm3, bit_list_right]
  · simp [out, d, b, a, Op.apply, hm7, hm4, Data.list]

theorem reachScanLoop_exec (mask active seen : List Bool) (cols : List (List Bool))
    (acc : List Data) (s : Store 12) (h0 : s 0 = columnsData cols)
    (h1 : s 1 = Data.list (mask.map Data.bit)) (h2 : s 2 = Data.list (active.map Data.bit))
    (h3 : s 3 = Data.list (seen.map Data.bit)) (h4 : s 4 = Data.list acc) (h10 : s 10 = .nil) :
    ∃ out c, Exec reachScanLoop s out c ∧ c ≤ cols.length * (12 * mask.length + 27) + 1 ∧
      out 4 = Data.list (((reachScan mask cols active seen).map Data.bit).reverse ++ acc) := by
  induction cols generalizing active seen acc s with
  | nil => exact ⟨s, 1, Exec.loop_nil h0, by simp, by simpa [reachScan] using h4⟩
  | cons col cols ih =>
    obtain ⟨mid, cb, hm, hcb, hm0, hm2, hm3, hm4⟩ := reachScanBody_exec mask col active seen cols acc s h0 h1 h2 h3 h4 h10
    have hm1 := (hm.frame 1 (by decide)).trans h1
    have hm10 := (hm.frame 10 (by decide)).trans h10
    obtain ⟨out, ct, ht, hct, ht4⟩ := ih active.tail seen.tail
      (Data.bit (seen.headD false || (active.headD false && !noOverlap mask col)) :: acc)
      mid hm0 hm1 hm2 hm3 hm4 hm10
    refine ⟨out, 1 + cb + ct, Exec.loop_pair (by simpa [columnsData, Data.list] using h0) hm ht, ?_, ?_⟩
    · simp only [List.length_cons]
      nlinarith
    · simpa [reachScan, List.reverse_cons, List.append_assoc] using ht4

theorem reachScan_length (mask active seen : List Bool) (cols : List (List Bool)) :
    (reachScan mask cols active seen).length = cols.length := by
  induction cols generalizing active seen with
  | nil => rfl
  | cons col cols ih => simp [reachScan, ih]

theorem reachStepCode_exec (mask active : List Bool) (cols : List (List Bool)) (s : Store 12)
    (h0 : s 0 = columnsData cols) (h1 : s 1 = Data.list (mask.map Data.bit))
    (h2 : s 2 = Data.list (active.map Data.bit)) :
    ∃ out c, Exec reachStepCode s out c ∧ c ≤ cols.length * (12 * mask.length + 33) + 11 ∧
      out 11 = Data.list ((reachScan mask cols active mask).map Data.bit) := by
  let a := (Op.clear (4 : Fin 12)).apply s
  let b := (Op.clear (10 : Fin 12)).apply a
  let d := (Op.copy (3 : Fin 12) 1).apply b
  obtain ⟨mid, c, hm, hc, hm4⟩ := reachScanLoop_exec mask active mask cols [] d
    (by simpa [d, b, a, Op.apply] using h0) (by simpa [d, b, a, Op.apply] using h1)
    (by simpa [d, b, a, Op.apply] using h2) (by simpa [d, b, a, Op.apply] using h1)
    (by simp [d, b, a, Op.apply, Data.list]) (by simp [d, b, a, Op.apply])
  let e := (Op.clear (11 : Fin 12)).apply mid
  obtain ⟨small, hr, _, ho, _, _⟩ := restoreLoop_exec ((reachScan mask cols active mask).map Data.bit).reverse []
    (e ∘ reachReverseRegisters) (by simpa [e, Op.apply, reachReverseRegisters] using hm4)
    (by simp [e, Op.apply, reachReverseRegisters, Data.list])
  obtain ⟨out, hout, hp⟩ := hr.rename reachReverseRegisters reachReverseRegisters_injective e rfl
  refine ⟨out, c + 6 * cols.length + 10, ?_, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.clear 4) s) (Exec.seq (Exec.op (.clear 10) a)
      (Exec.seq (Exec.op (.copy 3 1) b) (Exec.seq hm (Exec.seq (Exec.op (.clear 11) mid) hout))))
    convert hh using 1
    simp [reachScan_length]
    omega
  · nlinarith
  · simpa using (congrFun hp 1).trans ho

end GeneralizedSorting.Machine
