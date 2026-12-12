import GeneralizedSorting.MachineProcessedReach
import GeneralizedSorting.RepairInference

namespace GeneralizedSorting.Machine

def allReachRegisters : Fin 19 → Fin 24 := Fin.castLE (by decide)
def allReachWriteRegisters : Fin 5 → Fin 24 := ![0, 19, 11, 3, 4]
theorem allReachRegisters_injective : Function.Injective allReachRegisters := by decide
theorem allReachWriteRegisters_injective : Function.Injective allReachWriteRegisters := by decide

def reachGuard {N : ℕ} (Q : Finset (Fin N × Fin N)) (A T : Finset (Fin N)) (t x : Fin N) : Bool :=
  !decide (x ∈ T) || decide (processedReach Q A x t)

/-- Core predicate inputs Q12,A13,N17,t18; cursor19,index20,flag21,zero23. -/
def allReachTest : Code 24 := .seq (.op (.left 2 19)) (.branch 2 .skip
  (.seq (.op (.copy 16 20)) (.seq (processedReachCode.rename allReachRegisters)
    (.branch 2 (.op (.clear 21)) .skip))))
def allReachBody : Code 24 := .seq allReachTest
  (.seq (.op (.right 19 19)) (.op (.pair 20 23 20)))
def allReachLoop : Code 24 := .loop 19 allReachBody

def allReachCode : Code 24 := .seq (.op (.clear 20)) (.seq (.op (.clear 23))
  (.seq (.op (.pair 21 23 23)) allReachLoop))

/-- Candidate input T22; first remove t from the mask being tested. -/
def maximumCandidateCode : Code 24 := .seq (.op (.copy 19 22)) (.seq (.op (.copy 0 18))
  (.seq (.op (.clear 11)) (.seq (writeCode.rename allReachWriteRegisters) allReachCode)))

def maximumCandidateBudget (N : ℕ) : ℕ := N * (processedReachBudget N + 13) + 14 * N + 23

theorem allReachTest_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (A T : Finset (Fin N))
    (t x : Fin N) (xs : List (Fin N)) (b : Bool) (s : Store 24)
    (h12 : s 12 = columnsData (directedColumns Q)) (h13 : s 13 = Data.list ((remainingBits A).map Data.bit))
    (h17 : s 17 = Data.unary N) (h18 : s 18 = Data.unary t.val)
    (h19 : s 19 = Data.list (((x :: xs).map (fun v => decide (v ∈ T))).map Data.bit))
    (h20 : s 20 = Data.unary x.val) (h21 : s 21 = Data.bit b) :
    ∃ out c, Exec allReachTest s out c ∧ c ≤ processedReachBudget N + 8 ∧
      out 21 = Data.bit (b && reachGuard Q A T t x) := by
  let a := (Op.left (2 : Fin 24) 19).apply s
  have ha2 : a 2 = Data.bit (decide (x ∈ T)) := by simp [a, Op.apply, h19, Data.list, Data.left]
  by_cases hx : x ∈ T
  · let d := (Op.copy (16 : Fin 24) 20).apply a
    obtain ⟨small, c, he, hc, ho⟩ := processedReachCode_correct Q A x t (d ∘ allReachRegisters)
      (by simpa [d, a, Op.apply, allReachRegisters] using h12)
      (by simpa [d, a, Op.apply, allReachRegisters] using h13)
      (by simpa [d, a, Op.apply, allReachRegisters] using h20)
      (by simpa [d, a, Op.apply, allReachRegisters] using h17)
      (by simpa [d, a, Op.apply, allReachRegisters] using h18)
    obtain ⟨mid, hm, hp⟩ := he.rename allReachRegisters allReachRegisters_injective d rfl
    have hm2 := (congrFun hp 2).trans ho
    have hm21 : mid 21 = Data.bit b := by simpa [d, a, Op.apply] using (hm.frame 21 (by decide)).trans h21
    obtain ⟨out, ht, ht21⟩ : ∃ out, Exec (.branch 2 (.op (.clear 21)) .skip) mid out 2 ∧
        out 21 = Data.bit (b && decide (processedReach Q A x t)) := by
      by_cases hr : processedReach Q A x t
      · exact ⟨mid, Exec.branch_pair (by simpa [hr, Data.bit] using hm2) (Exec.skip _), by simpa [hr] using hm21⟩
      · refine ⟨(Op.clear (21 : Fin 24)).apply mid, Exec.branch_nil
          (by simpa [hr, Data.bit] using hm2) (Exec.op _ _), ?_⟩
        simp [Op.apply, hr, Data.bit]
    refine ⟨out, c + 8, ?_, by omega, by simpa [reachGuard, hx] using ht21⟩
    have hh := Exec.seq (Exec.op (.left 2 19) s) (Exec.branch_pair (a := .skip)
      (by simpa [hx, Data.bit] using ha2) (Exec.seq (Exec.op (.copy 16 20) a) (Exec.seq hm ht)))
    convert hh using 1
    omega
  · refine ⟨a, 4, Exec.seq (Exec.op _ _) (Exec.branch_nil (by simpa [hx, Data.bit] using ha2)
      (Exec.skip _)), by omega, ?_⟩
    simpa [a, Op.apply, reachGuard, hx] using h21

theorem allReachBody_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (A T : Finset (Fin N))
    (t x : Fin N) (xs : List (Fin N)) (b : Bool) (s : Store 24)
    (h12 : s 12 = columnsData (directedColumns Q)) (h13 : s 13 = Data.list ((remainingBits A).map Data.bit))
    (h17 : s 17 = Data.unary N) (h18 : s 18 = Data.unary t.val)
    (h19 : s 19 = Data.list (((x :: xs).map (fun v => decide (v ∈ T))).map Data.bit))
    (h20 : s 20 = Data.unary x.val) (h21 : s 21 = Data.bit b) (h23 : s 23 = .nil) :
    ∃ out c, Exec allReachBody s out c ∧ c ≤ processedReachBudget N + 12 ∧
      out 19 = Data.list ((xs.map (fun v => decide (v ∈ T))).map Data.bit) ∧
      out 20 = Data.unary (x.val + 1) ∧ out 21 = Data.bit (b && reachGuard Q A T t x) := by
  obtain ⟨mid, c, hm, hc, hm21⟩ := allReachTest_exec Q A T t x xs b s h12 h13 h17 h18 h19 h20 h21
  have hm19 := (hm.frame 19 (by decide)).trans h19
  have hm20 := (hm.frame 20 (by decide)).trans h20
  have hm23 := (hm.frame 23 (by decide)).trans h23
  let a := (Op.right (19 : Fin 24) 19).apply mid
  let out := (Op.pair (20 : Fin 24) 23 20).apply a
  refine ⟨out, c + 4, ?_, by omega, ?_, ?_, ?_⟩
  · have hh := Exec.seq hm (Exec.seq (Exec.op (.right 19 19) mid) (Exec.op (.pair 20 23 20) a))
    convert hh using 1
    omega
  · simp [out, a, Op.apply, hm19, Data.list, Data.right]
  · simp [out, a, Op.apply, hm20, hm23, Data.unary]
  · simpa [out, a, Op.apply] using hm21

theorem allReachLoop_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (A T : Finset (Fin N))
    (t : Fin N) (xs : List (Fin N)) (k : ℕ) (b : Bool) (s : Store 24)
    (hv : xs.map Fin.val = List.range' k xs.length)
    (h12 : s 12 = columnsData (directedColumns Q)) (h13 : s 13 = Data.list ((remainingBits A).map Data.bit))
    (h17 : s 17 = Data.unary N) (h18 : s 18 = Data.unary t.val)
    (h19 : s 19 = Data.list ((xs.map (fun v => decide (v ∈ T))).map Data.bit))
    (h20 : s 20 = Data.unary k) (h21 : s 21 = Data.bit b) (h23 : s 23 = .nil) :
    ∃ out c, Exec allReachLoop s out c ∧ c ≤ xs.length * (processedReachBudget N + 13) + 1 ∧
      out 21 = Data.bit (b && xs.all (reachGuard Q A T t)) := by
  induction xs generalizing k b s with
  | nil => exact ⟨s, 1, Exec.loop_nil h19, by simp, by simpa using h21⟩
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hv
    obtain ⟨mid, cb, hm, hcb, hm19, hm20, hm21⟩ := allReachBody_exec Q A T t x xs b s
      h12 h13 h17 h18 h19 (by simpa only [hv.1] using h20) h21 h23
    have hm12 := (hm.frame 12 (by decide)).trans h12
    have hm13 := (hm.frame 13 (by decide)).trans h13
    have hm17 := (hm.frame 17 (by decide)).trans h17
    have hm18 := (hm.frame 18 (by decide)).trans h18
    have hm23 := (hm.frame 23 (by decide)).trans h23
    obtain ⟨out, ct, ht, hct, ht21⟩ := ih (k + 1) (b && reachGuard Q A T t x) mid hv.2
      hm12 hm13 hm17 hm18 hm19 (by simpa only [hv.1] using hm20) hm21 hm23
    refine ⟨out, 1 + cb + ct, Exec.loop_pair (by simpa [Data.list] using h19) hm ht, ?_, ?_⟩
    · simp only [List.length_cons]
      nlinarith
    · simpa only [List.all_cons, Bool.and_assoc] using ht21

theorem allReachCode_correct {N : ℕ} (Q : Finset (Fin N × Fin N)) (A T : Finset (Fin N))
    (t : Fin N) (s : Store 24)
    (h12 : s 12 = columnsData (directedColumns Q)) (h13 : s 13 = Data.list ((remainingBits A).map Data.bit))
    (h17 : s 17 = Data.unary N) (h18 : s 18 = Data.unary t.val)
    (h19 : s 19 = Data.list ((remainingBits T).map Data.bit)) :
    ∃ out c, Exec allReachCode s out c ∧ c ≤ N * (processedReachBudget N + 13) + 7 ∧
      out 21 = Data.bit (decide (∀ x ∈ T, processedReach Q A x t)) := by
  let a := (Op.clear (20 : Fin 24)).apply s
  let b := (Op.clear (23 : Fin 24)).apply a
  let d := (Op.pair (21 : Fin 24) 23 23).apply b
  obtain ⟨out, c, he, hc, ho⟩ := allReachLoop_exec Q A T t (List.finRange N) 0 true d
    (by simp [List.map_coe_finRange, List.range'_eq_map_range])
    (by simpa [d, b, a, Op.apply] using h12) (by simpa [d, b, a, Op.apply] using h13)
    (by simpa [d, b, a, Op.apply] using h17) (by simpa [d, b, a, Op.apply] using h18)
    (by simpa [d, b, a, Op.apply, remainingBits] using h19)
    (by simp [d, b, a, Op.apply, Data.unary]) (by simp [d, b, a, Op.apply, Data.bit]) (by simp [d, b, a, Op.apply])
  refine ⟨out, c + 6, ?_, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.clear 20) s) (Exec.seq (Exec.op (.clear 23) a) (Exec.seq (Exec.op (.pair 21 23 23) b) he))
    convert hh using 1
    omega
  · simp only [List.length_finRange] at hc
    omega
  · have hh : (List.finRange N).all (reachGuard Q A T t) = decide (∀ x ∈ T, processedReach Q A x t) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_finRange, forall_true_left, decide_eq_true_eq]
      constructor
      · intro h x hx
        simpa [reachGuard, hx] using h x
      · intro h x
        by_cases hx : x ∈ T
        · simpa [reachGuard, hx] using h x hx
        · simp [reachGuard, hx]
    simpa only [Bool.true_and, hh] using ho

theorem maximumCandidateCode_correct {N : ℕ} (Q : Finset (Fin N × Fin N)) (A T : Finset (Fin N))
    (t : Fin N) (s : Store 24)
    (h12 : s 12 = columnsData (directedColumns Q)) (h13 : s 13 = Data.list ((remainingBits A).map Data.bit))
    (h17 : s 17 = Data.unary N) (h18 : s 18 = Data.unary t.val)
    (h22 : s 22 = Data.list ((remainingBits T).map Data.bit)) :
    ∃ out c, Exec maximumCandidateCode s out c ∧ c ≤ maximumCandidateBudget N ∧
      out 21 = Data.bit (decide (∀ x ∈ T, x = t ∨ processedReach Q A x t)) := by
  let a := (Op.copy (19 : Fin 24) 22).apply s
  let b := (Op.copy (0 : Fin 24) 18).apply a
  let d := (Op.clear (11 : Fin 24)).apply b
  obtain ⟨small, hw, ho⟩ := writeCode_set_exec t.val ((remainingBits T).map Data.bit) (Data.bit false)
    (d ∘ allReachWriteRegisters) (by simp [remainingBits_length])
    (by simpa [d, b, a, Op.apply, allReachWriteRegisters] using h18)
    (by simpa [d, b, a, Op.apply, allReachWriteRegisters] using h22)
    (by simp [d, b, a, Op.apply, allReachWriteRegisters, Data.bit])
  obtain ⟨mid, hm, hp⟩ := hw.rename allReachWriteRegisters allReachWriteRegisters_injective d rfl
  have hm19 : mid 19 = Data.list ((remainingBits (T.erase t)).map Data.bit) := by
    simpa only [remainingBits_erase, List.map_set] using (congrFun hp 1).trans ho
  obtain ⟨out, c, he, hc, he21⟩ := allReachCode_correct Q A (T.erase t) t mid
    (by simpa [d, b, a, Op.apply] using (hm.frame 12 (by decide)).trans h12)
    (by simpa [d, b, a, Op.apply] using (hm.frame 13 (by decide)).trans h13)
    (by simpa [d, b, a, Op.apply] using (hm.frame 17 (by decide)).trans h17)
    (by simpa [d, b, a, Op.apply] using (hm.frame 18 (by decide)).trans h18) hm19
  refine ⟨out, c + 14 * t.val + 16, ?_, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 19 22) s) (Exec.seq (Exec.op (.copy 0 18) a)
      (Exec.seq (Exec.op (.clear 11) b) (Exec.seq hm he)))
    convert hh using 1
    omega
  · have ht := t.isLt
    simp only [maximumCandidateBudget]
    omega
  · have hh : (∀ x ∈ T.erase t, processedReach Q A x t) ↔ (∀ x ∈ T, x = t ∨ processedReach Q A x t) := by
      constructor
      · intro h x hx
        by_cases heq : x = t
        · exact Or.inl heq
        · exact Or.inr (h x (Finset.mem_erase.mpr ⟨heq, hx⟩))
      · intro h x hx
        have hh := Finset.mem_erase.mp hx
        exact (h x hh.2).resolve_left hh.1
    simpa only [hh] using he21

end GeneralizedSorting.Machine
