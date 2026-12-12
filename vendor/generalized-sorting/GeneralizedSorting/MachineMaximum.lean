import GeneralizedSorting.MachineAllReach

namespace GeneralizedSorting.Machine

set_option maxRecDepth 4000

def maximumRegisters : Fin 24 → Fin 29 := Fin.castLE (by decide)
theorem maximumRegisters_injective : Function.Injective maximumRegisters := by decide

def maximumPredicate {N : ℕ} (Q : Finset (Fin N × Fin N)) (A T : Finset (Fin N)) (t : Fin N) : Bool :=
  decide (t ∈ T ∧ ∀ x ∈ T, x = t ∨ processedReach Q A x t)

/-- Public inputs Q12,A13,N17,T22. Outer cursor25,index26,result27,zero28. -/
def maximumTest : Code 29 := .seq (.op (.left 2 25)) (.branch 2 (.op (.clear 21))
  (.seq (.op (.copy 18 26)) (maximumCandidateCode.rename maximumRegisters)))
def maximumAccept : Code 29 := .seq (.op (.pair 27 26 28)) (.op (.clear 25))
def maximumAdvance : Code 29 := .seq (.op (.right 25 25)) (.op (.pair 26 28 26))
def maximumBody : Code 29 := .seq maximumTest (.seq (.branch 21 .skip maximumAccept) maximumAdvance)
def maximumLoop : Code 29 := .loop 25 maximumBody

def maximumCode : Code 29 := .seq (.op (.clear 26)) (.seq (.op (.clear 27))
  (.seq (.op (.clear 28)) (.seq (.op (.copy 25 22)) maximumLoop)))

def maximumBudget (N : ℕ) : ℕ := N * (maximumCandidateBudget N + 15) + 9

theorem maximumTest_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (A T : Finset (Fin N))
    (t : Fin N) (ts : List (Fin N)) (s : Store 29)
    (h12 : s 12 = columnsData (directedColumns Q)) (h13 : s 13 = Data.list ((remainingBits A).map Data.bit))
    (h17 : s 17 = Data.unary N) (h22 : s 22 = Data.list ((remainingBits T).map Data.bit))
    (h25 : s 25 = Data.list (((t :: ts).map (fun v => decide (v ∈ T))).map Data.bit))
    (h26 : s 26 = Data.unary t.val) :
    ∃ out c, Exec maximumTest s out c ∧ c ≤ maximumCandidateBudget N + 5 ∧
      out 21 = Data.bit (maximumPredicate Q A T t) := by
  let a := (Op.left (2 : Fin 29) 25).apply s
  have ha2 : a 2 = Data.bit (decide (t ∈ T)) := by simp [a, Op.apply, h25, Data.list, Data.left]
  by_cases ht : t ∈ T
  · let b := (Op.copy (18 : Fin 29) 26).apply a
    obtain ⟨small, c, he, hc, ho⟩ := maximumCandidateCode_correct Q A T t (b ∘ maximumRegisters)
      (by simpa [b, a, Op.apply, maximumRegisters] using h12)
      (by simpa [b, a, Op.apply, maximumRegisters] using h13)
      (by simpa [b, a, Op.apply, maximumRegisters] using h17)
      (by simpa [b, a, Op.apply, maximumRegisters] using h26)
      (by simpa [b, a, Op.apply, maximumRegisters] using h22)
    obtain ⟨out, hout, hp⟩ := he.rename maximumRegisters maximumRegisters_injective b rfl
    refine ⟨out, c + 5, ?_, by omega, ?_⟩
    · have hh := Exec.seq (Exec.op (.left 2 25) s) (Exec.branch_pair (a := .op (.clear 21))
        (by simpa [ht, Data.bit] using ha2) (Exec.seq (Exec.op (.copy 18 26) a) hout))
      convert hh using 1
      omega
    · simpa [maximumPredicate, ht] using (congrFun hp 21).trans ho
  · refine ⟨(Op.clear (21 : Fin 29)).apply a, 4, Exec.seq (Exec.op _ _)
      (Exec.branch_nil (by simpa [ht, Data.bit] using ha2) (Exec.op _ _)), by omega, ?_⟩
    simp [Op.apply, maximumPredicate, ht, Data.bit]

theorem maximumBody_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (A T : Finset (Fin N))
    (t : Fin N) (ts : List (Fin N)) (s : Store 29)
    (h12 : s 12 = columnsData (directedColumns Q)) (h13 : s 13 = Data.list ((remainingBits A).map Data.bit))
    (h17 : s 17 = Data.unary N) (h22 : s 22 = Data.list ((remainingBits T).map Data.bit))
    (h25 : s 25 = Data.list (((t :: ts).map (fun v => decide (v ∈ T))).map Data.bit))
    (h26 : s 26 = Data.unary t.val) (h27 : s 27 = .nil) (h28 : s 28 = .nil) :
    ∃ out c, Exec maximumBody s out c ∧ c ≤ maximumCandidateBudget N + 14 ∧
      out 25 = (if maximumPredicate Q A T t then .nil else Data.list ((ts.map (fun v => decide (v ∈ T))).map Data.bit)) ∧
      out 26 = Data.unary (t.val + 1) ∧
      out 27 = Data.optionUnary (if maximumPredicate Q A T t then some t.val else none) := by
  obtain ⟨mid, c, hm, hc, hm21⟩ := maximumTest_exec Q A T t ts s h12 h13 h17 h22 h25 h26
  have hm25 := (hm.frame 25 (by decide)).trans h25
  have hm26 := (hm.frame 26 (by decide)).trans h26
  have hm27 := (hm.frame 27 (by decide)).trans h27
  have hm28 := (hm.frame 28 (by decide)).trans h28
  obtain ⟨next, ca, ha, hca, ha25, ha26, ha27, ha28⟩ :
      ∃ next ca, Exec (.branch 21 .skip maximumAccept) mid next ca ∧ ca ≤ 4 ∧
        next 25 = (if maximumPredicate Q A T t then .nil else Data.list (((t :: ts).map (fun v => decide (v ∈ T))).map Data.bit)) ∧
        next 26 = Data.unary t.val ∧ next 27 = Data.optionUnary (if maximumPredicate Q A T t then some t.val else none) ∧
        next 28 = .nil := by
    cases ht : maximumPredicate Q A T t with
    | false =>
      simp only [ht] at hm21 ⊢
      exact ⟨mid, 2, Exec.branch_nil hm21 (Exec.skip _), by omega, by simpa using hm25, hm26,
        by simpa [Data.optionUnary] using hm27, hm28⟩
    | true =>
      simp only [ht] at hm21 ⊢
      let a := (Op.pair (27 : Fin 29) 26 28).apply mid
      let next := (Op.clear (25 : Fin 29)).apply a
      refine ⟨next, 4, Exec.branch_pair hm21 (Exec.seq (Exec.op _ _) (Exec.op _ _)), by omega, ?_, ?_, ?_, ?_⟩ <;>
        simp [next, a, Op.apply, hm26, hm28, Data.optionUnary]
  let a := (Op.right (25 : Fin 29) 25).apply next
  let out := (Op.pair (26 : Fin 29) 28 26).apply a
  refine ⟨out, c + ca + 5, ?_, by omega, ?_, ?_, ?_⟩
  · have hh := Exec.seq hm (Exec.seq ha (Exec.seq (Exec.op (.right 25 25) next) (Exec.op (.pair 26 28 26) a)))
    convert hh using 1
    omega
  · have hh : out 25 = (next 25).right := by simp [out, a, Op.apply]
    rw [hh, ha25]
    split <;> simp [Data.list, Data.right]
  · simp [out, a, Op.apply, ha26, ha28, Data.unary]
  · simpa [out, a, Op.apply] using ha27

theorem maximumLoop_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (A T : Finset (Fin N))
    (ts : List (Fin N)) (k : ℕ) (s : Store 29)
    (hv : ts.map Fin.val = List.range' k ts.length)
    (h12 : s 12 = columnsData (directedColumns Q)) (h13 : s 13 = Data.list ((remainingBits A).map Data.bit))
    (h17 : s 17 = Data.unary N) (h22 : s 22 = Data.list ((remainingBits T).map Data.bit))
    (h25 : s 25 = Data.list ((ts.map (fun v => decide (v ∈ T))).map Data.bit))
    (h26 : s 26 = Data.unary k) (h27 : s 27 = .nil) (h28 : s 28 = .nil) :
    ∃ out c, Exec maximumLoop s out c ∧ c ≤ ts.length * (maximumCandidateBudget N + 15) + 1 ∧
      out 27 = Data.optionUnary ((ts.find? (maximumPredicate Q A T)).map Fin.val) := by
  induction ts generalizing k s with
  | nil => exact ⟨s, 1, Exec.loop_nil h25, by simp, h27⟩
  | cons t ts ih =>
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hv
    obtain ⟨mid, cb, hm, hcb, hm25, hm26, hm27⟩ := maximumBody_exec Q A T t ts s h12 h13 h17 h22 h25
      (by simpa only [hv.1] using h26) h27 h28
    have hm12 := (hm.frame 12 (by decide)).trans h12
    have hm13 := (hm.frame 13 (by decide)).trans h13
    have hm17 := (hm.frame 17 (by decide)).trans h17
    have hm22 := (hm.frame 22 (by decide)).trans h22
    have hm28 := (hm.frame 28 (by decide)).trans h28
    cases ht : maximumPredicate Q A T t with
    | true =>
      simp only [ht] at hm25 hm27
      refine ⟨mid, 1 + cb + 1, Exec.loop_pair (by simpa [Data.list] using h25) hm (Exec.loop_nil hm25), ?_, ?_⟩
      · simp only [List.length_cons]
        nlinarith
      · simpa only [List.find?_cons, ht, Bool.true_eq, if_true, Option.map_some] using hm27
    | false =>
      simp only [ht] at hm25 hm27
      obtain ⟨out, ct, hh, hct, ho⟩ := ih (k + 1) mid hv.2 hm12 hm13 hm17 hm22 hm25
        (by simpa only [hv.1] using hm26) hm27 hm28
      refine ⟨out, 1 + cb + ct, Exec.loop_pair (by simpa [Data.list] using h25) hm hh, ?_, ?_⟩
      · simp only [List.length_cons]
        nlinarith
      · simpa only [List.find?_cons, ht, Bool.false_eq_true, if_false] using ho

theorem maximumCode_correct {N : ℕ} (Q : Finset (Fin N × Fin N)) (A T : Finset (Fin N)) (s : Store 29)
    (h12 : s 12 = columnsData (directedColumns Q)) (h13 : s 13 = Data.list ((remainingBits A).map Data.bit))
    (h17 : s 17 = Data.unary N) (h22 : s 22 = Data.list ((remainingBits T).map Data.bit)) :
    ∃ out c, Exec maximumCode s out c ∧ c ≤ maximumBudget N ∧
      out 27 = Data.optionUnary ((repairMaximum Q A T).map Fin.val) := by
  let a := (Op.clear (26 : Fin 29)).apply s
  let b := (Op.clear (27 : Fin 29)).apply a
  let d := (Op.clear (28 : Fin 29)).apply b
  let e := (Op.copy (25 : Fin 29) 22).apply d
  obtain ⟨out, c, he, hc, ho⟩ := maximumLoop_exec Q A T (List.finRange N) 0 e
    (by simp [List.map_coe_finRange, List.range'_eq_map_range])
    (by simpa [e, d, b, a, Op.apply] using h12) (by simpa [e, d, b, a, Op.apply] using h13)
    (by simpa [e, d, b, a, Op.apply] using h17) (by simpa [e, d, b, a, Op.apply] using h22)
    (by simpa [e, d, b, a, Op.apply, remainingBits] using h22)
    (by simp [e, d, b, a, Op.apply, Data.unary]) (by simp [e, d, b, a, Op.apply]) (by simp [e, d, b, a, Op.apply])
  refine ⟨out, c + 8, ?_, ?_, ho⟩
  · have hh := Exec.seq (Exec.op (.clear 26) s) (Exec.seq (Exec.op (.clear 27) a)
      (Exec.seq (Exec.op (.clear 28) b) (Exec.seq (Exec.op (.copy 25 22) d) he)))
    convert hh using 1
    omega
  · simp only [List.length_finRange] at hc
    simp only [maximumBudget]
    omega

theorem maximumBudget_polynomial (N : ℕ) :
    maximumBudget N = 12 * N ^ 5 + 33 * N ^ 4 + 62 * N ^ 3 + 83 * N ^ 2 + 38 * N + 9 := by
  simp only [maximumBudget, maximumCandidateBudget, processedReachBudget]
  ring

end GeneralizedSorting.Machine
