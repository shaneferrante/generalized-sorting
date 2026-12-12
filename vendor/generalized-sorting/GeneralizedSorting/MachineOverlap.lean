import GeneralizedSorting.GraphEncoding
import GeneralizedSorting.MachineRename

namespace GeneralizedSorting.Machine

/-- True exactly when the two bit lists have no common true position.
Missing positions in the second list are false. -/
def noOverlap : List Bool → List Bool → Bool
  | [], _ => true
  | x :: xs, ys => (!(x && ys.headD false)) && noOverlap xs ys.tail

/-- Registers 0/1 are the two list cursors, 2 the surviving truth flag,
3/4 scratch heads. -/
def overlapTest : Code 5 := .branch 3 .skip (.branch 4 .skip (.op (.clear 2)))
def overlapBody : Code 5 := .seq (.op (.left 3 0))
  (.seq (.op (.left 4 1)) (.seq overlapTest (.seq (.op (.right 0 0)) (.op (.right 1 1)))))
def overlapLoop : Code 5 := .loop 0 overlapBody
def noOverlapCode : Code 5 := .seq (.op (.clear 3)) (.seq (.op (.pair 2 3 3)) overlapLoop)

theorem bit_list_left (xs : List Bool) : (Data.list (xs.map Data.bit)).left = Data.bit (xs.headD false) := by
  cases xs <;> rfl

theorem bit_list_right (xs : List Bool) : (Data.list (xs.map Data.bit)).right = Data.list (xs.tail.map Data.bit) := by
  cases xs <;> rfl

theorem overlapTest_exec (x y b : Bool) (s : Store 5)
    (h3 : s 3 = Data.bit x) (h4 : s 4 = Data.bit y) (h2 : s 2 = Data.bit b) :
    ∃ out c, Exec overlapTest s out c ∧ c ≤ 3 ∧ out 2 = Data.bit (b && !(x && y)) := by
  cases x with
  | false => exact ⟨s, 2, Exec.branch_nil h3 (Exec.skip _), by omega, by simpa using h2⟩
  | true =>
    cases y with
    | false =>
      exact ⟨s, 3, Exec.branch_pair h3 (Exec.branch_nil h4 (Exec.skip _)), by omega, by simpa using h2⟩
    | true =>
      refine ⟨(Op.clear (2 : Fin 5)).apply s, 3,
        Exec.branch_pair h3 (Exec.branch_pair h4 (Exec.op _ _)), by omega, ?_⟩
      simp [Op.apply, Data.bit]

theorem overlapBody_exec (x : Bool) (xs ys : List Bool) (b : Bool) (s : Store 5)
    (h0 : s 0 = Data.list ((x :: xs).map Data.bit)) (h1 : s 1 = Data.list (ys.map Data.bit))
    (h2 : s 2 = Data.bit b) :
    ∃ out c, Exec overlapBody s out c ∧ c ≤ 11 ∧
      out 0 = Data.list (xs.map Data.bit) ∧ out 1 = Data.list (ys.tail.map Data.bit) ∧
      out 2 = Data.bit (b && !(x && ys.headD false)) := by
  let s1 := (Op.left (3 : Fin 5) 0).apply s
  let s2 := (Op.left (4 : Fin 5) 1).apply s1
  have hs23 : s2 3 = Data.bit x := by simp [s2, s1, Op.apply, h0, Data.list, Data.left]
  have hs24 : s2 4 = Data.bit (ys.headD false) := by simp [s2, s1, Op.apply, h1, bit_list_left]
  have hs22 : s2 2 = Data.bit b := by simpa [s2, s1, Op.apply] using h2
  obtain ⟨mid, c, hm, hc, hm2⟩ := overlapTest_exec x (ys.headD false) b s2 hs23 hs24 hs22
  have hm0 : mid 0 = Data.list ((x :: xs).map Data.bit) := by
    have hf := hm.frame 0 (by decide)
    simpa [s2, s1, Op.apply] using hf.trans h0
  have hm1 : mid 1 = Data.list (ys.map Data.bit) := by
    have hf := hm.frame 1 (by decide)
    simpa [s2, s1, Op.apply] using hf.trans h1
  let t := (Op.right (0 : Fin 5) 0).apply mid
  let out := (Op.right (1 : Fin 5) 1).apply t
  refine ⟨out, c + 8, ?_, by omega, ?_, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.left 3 0) s) (Exec.seq (Exec.op (.left 4 1) s1)
      (Exec.seq hm (Exec.seq (Exec.op (.right 0 0) mid) (Exec.op (.right 1 1) t))))
    convert hh using 1
    omega
  · simp [out, t, Op.apply, hm0, Data.list, Data.right]
  · simp [out, t, Op.apply, hm1, bit_list_right]
  · simpa [out, t, Op.apply] using hm2

theorem overlapLoop_exec (xs ys : List Bool) (b : Bool) (s : Store 5)
    (h0 : s 0 = Data.list (xs.map Data.bit)) (h1 : s 1 = Data.list (ys.map Data.bit))
    (h2 : s 2 = Data.bit b) :
    ∃ out c, Exec overlapLoop s out c ∧ c ≤ 12 * xs.length + 1 ∧ out 0 = .nil ∧
      out 2 = Data.bit (b && noOverlap xs ys) := by
  induction xs generalizing ys b s with
  | nil => exact ⟨s, 1, Exec.loop_nil h0, by simp, h0, by simpa [noOverlap] using h2⟩
  | cons x xs ih =>
    obtain ⟨mid, cb, hm, hcb, hm0, hm1, hm2⟩ := overlapBody_exec x xs ys b s h0 h1 h2
    obtain ⟨out, ct, ht, hct, ht0, ht2⟩ := ih ys.tail (b && !(x && ys.headD false)) mid hm0 hm1 hm2
    refine ⟨out, 1 + cb + ct, Exec.loop_pair (by simpa only [List.map_cons, Data.list, List.foldr_cons] using h0) hm ht,
      ?_, ht0, ?_⟩
    · simp only [List.length_cons]
      omega
    · simpa [noOverlap, Bool.and_assoc] using ht2

theorem noOverlapCode_exec (xs ys : List Bool) (s : Store 5)
    (h0 : s 0 = Data.list (xs.map Data.bit)) (h1 : s 1 = Data.list (ys.map Data.bit)) :
    ∃ out c, Exec noOverlapCode s out c ∧ c ≤ 12 * xs.length + 5 ∧ out 2 = Data.bit (noOverlap xs ys) := by
  let s1 := (Op.clear (3 : Fin 5)).apply s
  let s2 := (Op.pair (2 : Fin 5) 3 3).apply s1
  obtain ⟨out, c, he, hc, _, ho⟩ := overlapLoop_exec xs ys true s2
    (by simpa [s2, s1, Op.apply] using h0) (by simpa [s2, s1, Op.apply] using h1)
    (by simp [s2, s1, Op.apply, Data.bit])
  refine ⟨out, c + 4, ?_, by omega, by simpa using ho⟩
  have hh := Exec.seq (Exec.op (.clear 3) s) (Exec.seq (Exec.op (.pair 2 3 3) s1) he)
  convert hh using 1
  omega

end GeneralizedSorting.Machine
