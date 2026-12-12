import GeneralizedSorting.MachineReachScan
import GeneralizedSorting.FiniteClosure

namespace GeneralizedSorting.Machine

theorem reachScan_maps {α : Type*} (xs : List α) (mask : List Bool)
    (col : α → List Bool) (active seen : α → Bool) :
    reachScan mask (xs.map col) (xs.map active) (xs.map seen) =
      xs.map (fun v => seen v || (active v && !noOverlap mask (col v))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [reachScan, ih]

theorem reachScan_eq_reachStep {N : ℕ} (Q : Finset (Fin N × Fin N)) (A S : Finset (Fin N)) :
    reachScan (remainingBits S) (directedColumns Q) (remainingBits A) (remainingBits S) =
      remainingBits (reachStep Q A S) := by
  change reachScan (remainingBits S) ((List.finRange N).map (columnBits Q))
    ((List.finRange N).map (fun v => decide (v ∈ A))) ((List.finRange N).map (fun v => decide (v ∈ S))) = _
  rw [reachScan_maps]
  apply List.map_congr_left
  intro v hv
  apply Bool.eq_iff_iff.mpr
  simp [reachStep, Bool.eq_false_iff, noOverlap_column]

theorem reachStepCode_correct {N : ℕ} (Q : Finset (Fin N × Fin N)) (A S : Finset (Fin N))
    (s : Store 12) (h0 : s 0 = columnsData (directedColumns Q))
    (h1 : s 1 = Data.list ((remainingBits S).map Data.bit))
    (h2 : s 2 = Data.list ((remainingBits A).map Data.bit)) :
    ∃ out c, Exec reachStepCode s out c ∧ c ≤ 12 * N * N + 33 * N + 11 ∧
      out 11 = Data.list ((remainingBits (reachStep Q A S)).map Data.bit) := by
  obtain ⟨out, c, he, hc, ho⟩ := reachStepCode_exec (remainingBits S) (remainingBits A) (directedColumns Q) s h0 h1 h2
  refine ⟨out, c, he, ?_, ?_⟩
  · simp only [directedColumns_length, remainingBits_length] at hc
    nlinarith
  · simpa only [reachScan_eq_reachStep] using ho

/-- Iteration is executed from the current set, while saturate's definition
adds its final application outside the previous iterations. -/
theorem saturate_step_start {α : Type*} (f : Finset α → Finset α) (fuel : ℕ) (S : Finset α) :
    saturate f fuel (f S) = saturate f (fuel + 1) S := by
  induction fuel with
  | zero => rfl
  | succ n ih => simpa only [saturate] using congrArg f ih

def reachStepRegisters : Fin 12 → Fin 16 := Fin.castLE (by decide)
theorem reachStepRegisters_injective : Function.Injective reachStepRegisters := by decide

/-- Persistent inputs: 12=Q columns, 13=A mask, 14=current S, 15=fuel. -/
def reachIterBody : Code 16 := .seq (.op (.copy 0 12)) (.seq (.op (.copy 1 14))
  (.seq (.op (.copy 2 13)) (.seq (reachStepCode.rename reachStepRegisters)
    (.seq (.op (.copy 14 11)) (.op (.right 15 15))))))
def reachIterCode : Code 16 := .loop 15 reachIterBody

theorem reachIterBody_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (A S : Finset (Fin N))
    (fuel : ℕ) (s : Store 16) (h12 : s 12 = columnsData (directedColumns Q))
    (h13 : s 13 = Data.list ((remainingBits A).map Data.bit))
    (h14 : s 14 = Data.list ((remainingBits S).map Data.bit)) (h15 : s 15 = Data.unary (fuel + 1)) :
    ∃ out c, Exec reachIterBody s out c ∧ c ≤ 12 * N * N + 33 * N + 21 ∧
      out 14 = Data.list ((remainingBits (reachStep Q A S)).map Data.bit) ∧ out 15 = Data.unary fuel := by
  let a := (Op.copy (0 : Fin 16) 12).apply s
  let b := (Op.copy (1 : Fin 16) 14).apply a
  let d := (Op.copy (2 : Fin 16) 13).apply b
  obtain ⟨small, c, he, hc, ho⟩ := reachStepCode_correct Q A S (d ∘ reachStepRegisters)
    (by simpa [d, b, a, Op.apply, reachStepRegisters] using h12)
    (by simpa [d, b, a, Op.apply, reachStepRegisters] using h14)
    (by simpa [d, b, a, Op.apply, reachStepRegisters] using h13)
  obtain ⟨mid, hm, hp⟩ := he.rename reachStepRegisters reachStepRegisters_injective d rfl
  have hm11 := (congrFun hp 11).trans ho
  have hm15 : mid 15 = Data.unary (fuel + 1) := by simpa [d, b, a, Op.apply] using (hm.frame 15 (by decide)).trans h15
  let e := (Op.copy (14 : Fin 16) 11).apply mid
  let out := (Op.right (15 : Fin 16) 15).apply e
  refine ⟨out, c + 10, ?_, by omega, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 0 12) s) (Exec.seq (Exec.op (.copy 1 14) a)
      (Exec.seq (Exec.op (.copy 2 13) b) (Exec.seq hm (Exec.seq (Exec.op (.copy 14 11) mid)
        (Exec.op (.right 15 15) e)))))
    convert hh using 1
    omega
  · simpa [out, e, Op.apply] using hm11
  · simp [out, e, Op.apply, hm15, Data.unary, Data.right]

theorem reachIterCode_correct {N : ℕ} (Q : Finset (Fin N × Fin N)) (A S : Finset (Fin N))
    (fuel : ℕ) (s : Store 16) (h12 : s 12 = columnsData (directedColumns Q))
    (h13 : s 13 = Data.list ((remainingBits A).map Data.bit))
    (h14 : s 14 = Data.list ((remainingBits S).map Data.bit)) (h15 : s 15 = Data.unary fuel) :
    ∃ out c, Exec reachIterCode s out c ∧ c ≤ fuel * (12 * N * N + 33 * N + 22) + 1 ∧
      out 14 = Data.list ((remainingBits (saturate (reachStep Q A) fuel S)).map Data.bit) ∧ out 15 = .nil := by
  induction fuel generalizing S s with
  | zero => exact ⟨s, 1, Exec.loop_nil h15, by simp, h14, h15⟩
  | succ fuel ih =>
    obtain ⟨mid, cb, hm, hcb, hm14, hm15⟩ := reachIterBody_exec Q A S fuel s h12 h13 h14 h15
    have hm12 := (hm.frame 12 (by decide)).trans h12
    have hm13 := (hm.frame 13 (by decide)).trans h13
    obtain ⟨out, ct, ht, hct, ht14, ht15⟩ := ih (reachStep Q A S) mid hm12 hm13 hm14 hm15
    refine ⟨out, 1 + cb + ct, Exec.loop_pair h15 hm ht, ?_, ?_, ht15⟩
    · nlinarith
    · simpa only [saturate_step_start] using ht14

end GeneralizedSorting.Machine
