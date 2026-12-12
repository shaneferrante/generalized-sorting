import GeneralizedSorting.MachineLookup

namespace GeneralizedSorting.Machine

/-- Registers: 0 remaining list, 1 unary length, 2 nil. -/
def lengthBody : Code 3 := .seq (.op (.right 0 0)) (.op (.pair 1 2 1))
def lengthLoop : Code 3 := .loop 0 lengthBody
def lengthCode : Code 3 := .seq (.op (.clear 1)) (.seq (.op (.clear 2)) lengthLoop)

theorem lengthLoop_exec (xs : List Data) (n : ℕ) (s : Store 3)
    (h0 : s 0 = Data.list xs) (h1 : s 1 = Data.unary n) (h2 : s 2 = .nil) :
    ∃ t, Exec lengthLoop s t (4 * xs.length + 1) ∧ t 0 = .nil ∧
      t 1 = Data.unary (n + xs.length) ∧ t 2 = .nil := by
  induction xs generalizing n s with
  | nil =>
    refine ⟨s, Exec.loop_nil h0, h0, ?_, h2⟩
    simpa using h1
  | cons x xs ih =>
    let t := (Op.pair (1 : Fin 3) 2 1).apply ((Op.right 0 0).apply s)
    have ht0 : t 0 = Data.list xs := by simp [t, Op.apply, h0, Data.list, Data.right]
    have ht1 : t 1 = Data.unary (n + 1) := by simp [t, Op.apply, h1, h2, Data.unary]
    have ht2 : t 2 = .nil := by simp [t, Op.apply, h2]
    obtain ⟨u, hu, hu0, hu1, hu2⟩ := ih (n + 1) t ht0 ht1 ht2
    refine ⟨u, ?_, hu0, ?_, hu2⟩
    · have hb : Exec lengthBody s t 3 := Exec.seq (Exec.op _ _) (Exec.op _ _)
      have hh := Exec.loop_pair (r := (0 : Fin 3)) (by simpa only [Data.list, List.foldr_cons] using h0) hb hu
      convert hh using 1
      simp
      omega
    · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hu1

theorem lengthCode_exec (xs : List Data) (s : Store 3) (h0 : s 0 = Data.list xs) :
    ∃ t, Exec lengthCode s t (4 * xs.length + 5) ∧ t 1 = Data.unary xs.length ∧ t 0 = .nil := by
  let s1 := (Op.clear (1 : Fin 3)).apply s
  let s2 := (Op.clear (2 : Fin 3)).apply s1
  obtain ⟨t, ht, ht0, ht1, _⟩ := lengthLoop_exec xs 0 s2
    (by simpa [s2, s1, Op.apply] using h0) (by simp [s2, s1, Op.apply, Data.unary]) (by simp [s2, Op.apply])
  refine ⟨t, ?_, ?_, ht0⟩
  · have hh := Exec.seq (Exec.op (.clear 1) s) (Exec.seq (Exec.op (.clear 2) s1) ht)
    convert hh using 1
    omega
  · simpa using ht1

end GeneralizedSorting.Machine
