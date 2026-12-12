import GeneralizedSorting.MachineOverlap

namespace GeneralizedSorting.Machine

/-- The first eligible column index, with missing eligibility bits false. -/
def sourceScan (mask : List Bool) : List (List Bool) → List Bool → ℕ → Option ℕ
  | [], _, _ => none
  | col :: cols, flags, k =>
    if flags.headD false && noOverlap mask col then some k
    else sourceScan mask cols flags.tail (k + 1)

def Data.optionUnary : Option ℕ → Data
  | none => .nil
  | some k => .pair (Data.unary k) .nil

def columnsData (cols : List (List Bool)) : Data :=
  Data.list (cols.map (fun col => Data.list (col.map Data.bit)))

def sourceOverlapRegisters : Fin 5 → Fin 11 := ![6, 5, 7, 8, 9]
theorem sourceOverlapRegisters_injective : Function.Injective sourceOverlapRegisters := by decide

/-- Inputs: 0 columns, 1 original mask, 2 eligibility cursor. Output: 7.
The index 3, result 4, and zero register 10 are preserved. -/
def sourceCheck : Code 11 := .seq (.op (.left 8 2))
  (.branch 8 (.op (.clear 7)) (.seq (.op (.left 5 0))
    (.seq (.op (.copy 6 1)) (noOverlapCode.rename sourceOverlapRegisters))))

def sourceAccept : Code 11 := .seq (.op (.pair 4 3 10)) (.op (.clear 0))
def sourceAdvance : Code 11 := .seq (.op (.right 0 0))
  (.seq (.op (.right 2 2)) (.op (.pair 3 10 3)))
def sourceBody : Code 11 := .seq sourceCheck
  (.seq (.branch 7 .skip sourceAccept) sourceAdvance)
def sourceLoop : Code 11 := .loop 0 sourceBody

def pickSourceCode : Code 11 := .seq (.op (.clear 3)) (.seq (.op (.clear 4))
  (.seq (.op (.clear 10)) (.seq (.op (.copy 2 1)) sourceLoop)))

theorem sourceCheck_exec (mask col : List Bool) (cols : List (List Bool))
    (flags : List Bool) (s : Store 11)
    (h0 : s 0 = columnsData (col :: cols))
    (h1 : s 1 = Data.list (mask.map Data.bit))
    (h2 : s 2 = Data.list (flags.map Data.bit)) :
    ∃ out c, Exec sourceCheck s out c ∧ c ≤ 12 * mask.length + 12 ∧
      out 7 = Data.bit (flags.headD false && noOverlap mask col) := by
  let s1 := (Op.left (8 : Fin 11) 2).apply s
  have hs18 : s1 8 = Data.bit (flags.headD false) := by simp [s1, Op.apply, h2, bit_list_left]
  cases hb : flags.headD false with
  | false =>
    simp only [hb] at hs18 ⊢
    let out := (Op.clear (7 : Fin 11)).apply s1
    refine ⟨out, 4, Exec.seq (Exec.op _ _) (Exec.branch_nil (by simpa only [Data.bit] using hs18)
      (Exec.op _ _)), by omega, ?_⟩
    simp [out, Op.apply, Data.bit]
  | true =>
    simp only [hb] at hs18 ⊢
    let s2 := (Op.left (5 : Fin 11) 0).apply s1
    let s3 := (Op.copy (6 : Fin 11) 1).apply s2
    have hs36 : s3 6 = Data.list (mask.map Data.bit) := by simpa [s3, s2, s1, Op.apply] using h1
    have hs35 : s3 5 = Data.list (col.map Data.bit) := by
      simp [s3, s2, s1, Op.apply, h0, columnsData, Data.list, Data.left]
    obtain ⟨small, c, he, hc, ho⟩ := noOverlapCode_exec mask col (s3 ∘ sourceOverlapRegisters) hs36 hs35
    obtain ⟨out, hout, hp⟩ := he.rename sourceOverlapRegisters sourceOverlapRegisters_injective s3 rfl
    refine ⟨out, c + 7, ?_, by omega, ?_⟩
    · have hh := Exec.seq (Exec.op (.left 8 2) s) (Exec.branch_pair (a := .op (.clear 7))
        (by simpa only [Data.bit] using hs18)
        (Exec.seq (Exec.op (.left 5 0) s1) (Exec.seq (Exec.op (.copy 6 1) s2) hout)))
      convert hh using 1
      omega
    · simpa using (congrFun hp 2).trans ho

theorem sourceBody_exec (mask col : List Bool) (cols : List (List Bool))
    (flags : List Bool) (k : ℕ) (s : Store 11)
    (h0 : s 0 = columnsData (col :: cols))
    (h1 : s 1 = Data.list (mask.map Data.bit))
    (h2 : s 2 = Data.list (flags.map Data.bit))
    (h3 : s 3 = Data.unary k) (h4 : s 4 = .nil) (h10 : s 10 = .nil) :
    ∃ out c, Exec sourceBody s out c ∧ c ≤ 12 * mask.length + 23 ∧
      out 0 = (if flags.headD false && noOverlap mask col then .nil else columnsData cols) ∧
      out 2 = Data.list (flags.tail.map Data.bit) ∧ out 3 = Data.unary (k + 1) ∧
      out 4 = Data.optionUnary (if flags.headD false && noOverlap mask col then some k else none) := by
  obtain ⟨mid, cc, hm, hcc, hm7⟩ := sourceCheck_exec mask col cols flags s h0 h1 h2
  have hm0 := (hm.frame 0 (by decide)).trans h0
  have hm2 := (hm.frame 2 (by decide)).trans h2
  have hm3 := (hm.frame 3 (by decide)).trans h3
  have hm4 := (hm.frame 4 (by decide)).trans h4
  have hm10 := (hm.frame 10 (by decide)).trans h10
  have ha : ∃ after cd, Exec (.branch 7 .skip sourceAccept) mid after cd ∧ cd ≤ 4 ∧
      after 0 = (if flags.headD false && noOverlap mask col then .nil else columnsData (col :: cols)) ∧
      after 2 = Data.list (flags.map Data.bit) ∧ after 3 = Data.unary k ∧ after 10 = .nil ∧
      after 4 = Data.optionUnary (if flags.headD false && noOverlap mask col then some k else none) := by
    cases hb : flags.headD false && noOverlap mask col with
    | false =>
      simp only [hb] at hm7 ⊢
      exact ⟨mid, 2, Exec.branch_nil (by simpa [Data.bit] using hm7) (Exec.skip _),
        by omega, by simpa using hm0, hm2, hm3, hm10, by simpa [Data.optionUnary] using hm4⟩
    | true =>
      simp only [hb] at hm7 ⊢
      let t := (Op.pair (4 : Fin 11) 3 10).apply mid
      let after := (Op.clear (0 : Fin 11)).apply t
      refine ⟨after, 4, Exec.branch_pair (by simpa [Data.bit] using hm7)
        (Exec.seq (Exec.op _ _) (Exec.op _ _)), by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [after, t, Op.apply, hm2, hm3, hm10, Data.optionUnary]
  obtain ⟨after, cd, hd, hcd, hd0, hd2, hd3, hd10, hd4⟩ := ha
  let a := (Op.right (0 : Fin 11) 0).apply after
  let b := (Op.right (2 : Fin 11) 2).apply a
  let out := (Op.pair (3 : Fin 11) 10 3).apply b
  refine ⟨out, cc + cd + 7, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · have hh := Exec.seq hm (Exec.seq hd (Exec.seq (Exec.op (.right 0 0) after)
      (Exec.seq (Exec.op (.right 2 2) a) (Exec.op (.pair 3 10 3) b))))
    convert hh using 1
    omega
  · have h : out 0 = (after 0).right := by simp [out, b, a, Op.apply]
    rw [h, hd0]
    split <;> simp [columnsData, Data.list, Data.right]
  · simp [out, b, a, Op.apply, hd2, bit_list_right]
  · simp [out, b, a, Op.apply, hd3, hd10, Data.unary]
  · simpa [out, b, a, Op.apply] using hd4

theorem sourceLoop_exec (mask : List Bool) (cols : List (List Bool))
    (flags : List Bool) (k : ℕ) (s : Store 11)
    (h0 : s 0 = columnsData cols) (h1 : s 1 = Data.list (mask.map Data.bit))
    (h2 : s 2 = Data.list (flags.map Data.bit))
    (h3 : s 3 = Data.unary k) (h4 : s 4 = .nil) (h10 : s 10 = .nil) :
    ∃ out c, Exec sourceLoop s out c ∧ c ≤ cols.length * (12 * mask.length + 24) + 1 ∧
      out 0 = .nil ∧ out 4 = Data.optionUnary (sourceScan mask cols flags k) := by
  induction cols generalizing flags k s with
  | nil => exact ⟨s, 1, Exec.loop_nil h0, by simp, h0, by simpa [sourceScan, Data.optionUnary] using h4⟩
  | cons col cols ih =>
    obtain ⟨mid, cb, hm, hcb, hm0, hm2, hm3, hm4⟩ := sourceBody_exec mask col cols flags k s h0 h1 h2 h3 h4 h10
    have hm1 := (hm.frame 1 (by decide)).trans h1
    have hm10 := (hm.frame 10 (by decide)).trans h10
    cases hb : flags.headD false && noOverlap mask col with
    | true =>
      simp only [sourceScan, hb] at hm0 hm4 ⊢
      have hm0' : mid 0 = .nil := by simpa using hm0
      refine ⟨mid, 1 + cb + 1, Exec.loop_pair (by simpa [columnsData, Data.list] using h0) hm
        (Exec.loop_nil hm0'), ?_, hm0', ?_⟩
      · simp only [List.length_cons]
        nlinarith
      · simpa using hm4
    | false =>
      simp only [sourceScan, hb] at hm0 hm4 ⊢
      obtain ⟨out, ct, ht, hct, ht0, ht4⟩ := ih flags.tail (k + 1) mid (by simpa using hm0)
        hm1 hm2 hm3 (by simpa [Data.optionUnary] using hm4) hm10
      refine ⟨out, 1 + cb + ct, Exec.loop_pair (by simpa [columnsData, Data.list] using h0) hm ht, ?_, ht0, ?_⟩
      · simp only [List.length_cons]
        nlinarith
      · simpa using ht4

theorem pickSourceCode_exec (mask : List Bool) (cols : List (List Bool)) (s : Store 11)
    (h0 : s 0 = columnsData cols) (h1 : s 1 = Data.list (mask.map Data.bit)) :
    ∃ out c, Exec pickSourceCode s out c ∧ c ≤ cols.length * (12 * mask.length + 24) + 9 ∧
      out 4 = Data.optionUnary (sourceScan mask cols mask 0) := by
  let a := (Op.clear (3 : Fin 11)).apply s
  let b := (Op.clear (4 : Fin 11)).apply a
  let d := (Op.clear (10 : Fin 11)).apply b
  let e := (Op.copy (2 : Fin 11) 1).apply d
  obtain ⟨out, c, he, hc, _, ho⟩ := sourceLoop_exec mask cols mask 0 e
    (by simpa [e, d, b, a, Op.apply] using h0) (by simpa [e, d, b, a, Op.apply] using h1)
    (by simpa [e, d, b, a, Op.apply] using h1) (by simp [e, d, b, a, Op.apply, Data.unary])
    (by simp [e, d, b, a, Op.apply]) (by simp [e, d, b, a, Op.apply])
  refine ⟨out, c + 8, ?_, by omega, ho⟩
  have hh := Exec.seq (Exec.op (.clear 3) s) (Exec.seq (Exec.op (.clear 4) a)
    (Exec.seq (Exec.op (.clear 10) b) (Exec.seq (Exec.op (.copy 2 1) d) he)))
  convert hh using 1
  omega

end GeneralizedSorting.Machine
