import GeneralizedSorting.MachineData

namespace GeneralizedSorting.Machine

/-- Index register 0, list register 1, result register 2. Nil is the specified
out-of-range result. No host list lookup occurs in this machine code. -/
def lookupLoop : Code 3 := .loop 0 (.seq (.op (.right 1 1)) (.op (.right 0 0)))
def lookupCode : Code 3 := .seq lookupLoop (.op (.left 2 1))

theorem Data.right_list (xs : List Data) : (Data.list xs).right = Data.list xs.tail := by
  cases xs <;> rfl

theorem Data.left_drop (xs : List Data) (k : ℕ) :
    (Data.list (xs.drop k)).left = xs[k]?.getD .nil := by
  induction k generalizing xs with
  | zero => cases xs <;> rfl
  | succ k ih =>
    cases xs with
    | nil => simp [Data.list, Data.left]
    | cons x xs => simpa using ih xs

theorem lookupLoop_exec (k : ℕ) (xs : List Data) (s : Store 3)
    (h0 : s 0 = Data.unary k) (h1 : s 1 = Data.list xs) :
    ∃ t, Exec lookupLoop s t (4 * k + 1) ∧ t 0 = .nil ∧ t 1 = Data.list (xs.drop k) ∧ t 2 = s 2 := by
  induction k generalizing xs s with
  | zero =>
    refine ⟨s, ?_, h0, ?_, rfl⟩
    · exact Exec.loop_nil h0
    · simpa using h1
  | succ k ih =>
    let t := (Op.right (0 : Fin 3) 0).apply ((Op.right 1 1).apply s)
    have ht0 : t 0 = Data.unary k := by simp [t, Op.apply, h0, Data.unary, Data.right]
    have ht1 : t 1 = Data.list xs.tail := by simp [t, Op.apply, h1, Data.right_list]
    have ht2 : t 2 = s 2 := by simp [t, Op.apply]
    obtain ⟨u, hu, hu0, hu1, hu2⟩ := ih xs.tail t ht0 ht1
    refine ⟨u, ?_, hu0, ?_, hu2.trans ht2⟩
    · have hb : Exec (.seq (.op (.right 1 1)) (.op (.right 0 0))) s t 3 :=
        Exec.seq (Exec.op _ _) (Exec.op _ _)
      have hh := Exec.loop_pair (r := (0 : Fin 3)) (by simpa [Data.unary] using h0) hb hu
      convert hh using 1
      omega
    · cases xs <;> simpa using hu1

theorem lookupCode_exec (k : ℕ) (xs : List Data) (s : Store 3)
    (h0 : s 0 = Data.unary k) (h1 : s 1 = Data.list xs) :
    ∃ t, Exec lookupCode s t (4 * k + 3) ∧ t 2 = xs[k]?.getD .nil ∧
      t 0 = .nil ∧ t 1 = Data.list (xs.drop k) := by
  obtain ⟨t, ht, ht0, ht1, _⟩ := lookupLoop_exec k xs s h0 h1
  refine ⟨(Op.left (2 : Fin 3) 1).apply t, ?_, ?_, ?_, ?_⟩
  · have hh := Exec.seq ht (Exec.op (.left 2 1) t)
    convert hh using 1
    omega
  · simp [Op.apply, ht1, Data.left_drop]
  · simp [Op.apply, ht0]
  · simp [Op.apply, ht1]

def lookupInitial (k : ℕ) (xs : List Data) : Store 3 :=
  ![Data.unary k, Data.list xs, .nil]

theorem lookupCode_run (k : ℕ) (xs : List Data) :
    (run (4 * k + 3) ⟨[lookupCode], lookupInitial k xs⟩).pending = [] ∧
      (run (4 * k + 3) ⟨[lookupCode], lookupInitial k xs⟩).store 2 = xs[k]?.getD .nil := by
  obtain ⟨t, ht, hout, _, _⟩ := lookupCode_exec k xs (lookupInitial k xs) rfl rfl
  rw [ht.run]
  exact ⟨rfl, hout⟩

theorem lookupCode_steps_bound (B k : ℕ) (hk : k ≤ B) : 4 * k + 3 ≤ 4 * B + 3 := by omega

end GeneralizedSorting.Machine
