import GeneralizedSorting.MachineLookup

namespace GeneralizedSorting.Machine

/-- Five-register list update. Registers: 0 index, 1 list/result, 2 new value,
3 reversed prefix, 4 temporary head. It also supports append at index length. -/
def writeScanBody : Code 5 := .seq (.op (.left 4 1))
  (.seq (.op (.pair 3 4 3)) (.seq (.op (.right 1 1)) (.op (.right 0 0))))
def writeScanLoop : Code 5 := .loop 0 writeScanBody

def restoreBody : Code 5 := .seq (.op (.left 4 3))
  (.seq (.op (.pair 1 4 1)) (.op (.right 3 3)))
def restoreLoop : Code 5 := .loop 3 restoreBody

def writeCode : Code 5 := .seq (.op (.clear 3))
  (.seq writeScanLoop (.seq (.op (.right 1 1)) (.seq (.op (.pair 1 2 1)) restoreLoop)))

def writeScanState (s : Store 5) : Store 5 :=
  (Op.right (0 : Fin 5) 0).apply ((Op.right 1 1).apply
    ((Op.pair 3 4 3).apply ((Op.left 4 1).apply s)))

theorem writeScanBody_exec (s : Store 5) : Exec writeScanBody s (writeScanState s) 7 :=
  Exec.seq (Exec.op _ _) (Exec.seq (Exec.op _ _) (Exec.seq (Exec.op _ _) (Exec.op _ _)))

theorem writeScanLoop_exec (k : ℕ) (xs ys : List Data) (s : Store 5)
    (hk : k ≤ xs.length) (h0 : s 0 = Data.unary k)
    (h1 : s 1 = Data.list xs) (h3 : s 3 = Data.list ys) :
    ∃ t, Exec writeScanLoop s t (8 * k + 1) ∧
      t 0 = .nil ∧ t 1 = Data.list (xs.drop k) ∧
      t 3 = Data.list ((xs.take k).reverse ++ ys) ∧ t 2 = s 2 := by
  induction k generalizing xs ys s with
  | zero =>
    refine ⟨s, Exec.loop_nil h0, h0, ?_, ?_, rfl⟩
    · simpa using h1
    · simpa using h3
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons x xs =>
      let t := writeScanState s
      have ht0 : t 0 = Data.unary k := by simp [t, writeScanState, Op.apply, h0, Data.unary, Data.right]
      have ht1 : t 1 = Data.list xs := by simp [t, writeScanState, Op.apply, h1, Data.list, Data.right]
      have ht3 : t 3 = Data.list (x :: ys) := by simp [t, writeScanState, Op.apply, h1, h3, Data.list, Data.left]
      have ht2 : t 2 = s 2 := by simp [t, writeScanState, Op.apply]
      obtain ⟨u, hu, hu0, hu1, hu3, hu2⟩ := ih xs (x :: ys) t (by simpa using Nat.le_of_succ_le_succ hk) ht0 ht1 ht3
      refine ⟨u, ?_, hu0, ?_, ?_, hu2.trans ht2⟩
      · have hh := Exec.loop_pair (r := (0 : Fin 5)) (by simpa [Data.unary] using h0) (writeScanBody_exec s) hu
        convert hh using 1
        omega
      · simpa using hu1
      · simpa [List.reverse_cons, List.append_assoc] using hu3

def restoreState (s : Store 5) : Store 5 :=
  (Op.right (3 : Fin 5) 3).apply ((Op.pair 1 4 1).apply ((Op.left 4 3).apply s))

theorem restoreBody_exec (s : Store 5) : Exec restoreBody s (restoreState s) 5 :=
  Exec.seq (Exec.op _ _) (Exec.seq (Exec.op _ _) (Exec.op _ _))

theorem restoreLoop_exec (xs ys : List Data) (s : Store 5)
    (h3 : s 3 = Data.list xs) (h1 : s 1 = Data.list ys) :
    ∃ t, Exec restoreLoop s t (6 * xs.length + 1) ∧ t 3 = .nil ∧
      t 1 = Data.list (xs.reverse ++ ys) ∧ t 0 = s 0 ∧ t 2 = s 2 := by
  induction xs generalizing ys s with
  | nil =>
    refine ⟨s, Exec.loop_nil h3, h3, ?_, rfl, rfl⟩
    simpa using h1
  | cons x xs ih =>
    let t := restoreState s
    have ht3 : t 3 = Data.list xs := by simp [t, restoreState, Op.apply, h3, Data.list, Data.right]
    have ht1 : t 1 = Data.list (x :: ys) := by simp [t, restoreState, Op.apply, h3, h1, Data.list, Data.left]
    have ht0 : t 0 = s 0 := by simp [t, restoreState, Op.apply]
    have ht2 : t 2 = s 2 := by simp [t, restoreState, Op.apply]
    obtain ⟨u, hu, hu3, hu1, hu0, hu2⟩ := ih (x :: ys) t ht3 ht1
    refine ⟨u, ?_, hu3, ?_, hu0.trans ht0, hu2.trans ht2⟩
    · have hh := Exec.loop_pair (r := (3 : Fin 5)) (by simpa only [Data.list, List.foldr_cons] using h3)
        (restoreBody_exec s) hu
      convert hh using 1
      simp
      omega
    · simpa [List.reverse_cons, List.append_assoc] using hu1

theorem writeCode_exec (k : ℕ) (xs : List Data) (value : Data) (s : Store 5)
    (hk : k ≤ xs.length) (h0 : s 0 = Data.unary k) (h1 : s 1 = Data.list xs) (h2 : s 2 = value) :
    ∃ t, Exec writeCode s t (14 * k + 9) ∧
      t 1 = Data.list (xs.take k ++ value :: xs.drop (k + 1)) ∧ t 0 = .nil ∧ t 2 = value := by
  let s0 := (Op.clear (3 : Fin 5)).apply s
  obtain ⟨t, ht, ht0, ht1, ht3, ht2⟩ := writeScanLoop_exec k xs [] s0 hk
    (by simpa [s0, Op.apply] using h0) (by simpa [s0, Op.apply] using h1) (by simp [s0, Op.apply, Data.list])
  let s1 := (Op.right (1 : Fin 5) 1).apply t
  let s2 := (Op.pair (1 : Fin 5) 2 1).apply s1
  have hs21 : s2 1 = Data.list (value :: xs.drop (k + 1)) := by
    change s2 1 = Data.pair value (Data.list (xs.drop (k + 1)))
    simp [s2, s1, Op.apply, ht1, ht2, s0, h2, Data.right_list, List.tail_drop]
  have hs23 : s2 3 = Data.list (xs.take k).reverse := by simpa [s2, s1, Op.apply] using ht3
  have hs20 : s2 0 = .nil := by simpa [s2, s1, Op.apply] using ht0
  have hs22 : s2 2 = value := by simpa [s2, s1, s0, Op.apply, h2] using ht2
  obtain ⟨u, hu, _, hu1, hu0, hu2⟩ := restoreLoop_exec (xs.take k).reverse (value :: xs.drop (k + 1)) s2 hs23 hs21
  refine ⟨u, ?_, ?_, hu0.trans hs20, hu2.trans hs22⟩
  · have hh := Exec.seq (Exec.op (.clear 3) s) (Exec.seq ht
      (Exec.seq (Exec.op (.right 1 1) t) (Exec.seq (Exec.op (.pair 1 2 1) s1) hu)))
    have hlen : ((xs.take k).reverse).length = k := by simp [List.length_take, Nat.min_eq_left hk]
    convert hh using 1
    simp only [hlen]
    omega
  · simpa using hu1


theorem writeCode_set_exec (k : ℕ) (xs : List Data) (value : Data) (s : Store 5)
    (hk : k < xs.length) (h0 : s 0 = Data.unary k) (h1 : s 1 = Data.list xs) (h2 : s 2 = value) :
    ∃ t, Exec writeCode s t (14 * k + 9) ∧ t 1 = Data.list (xs.set k value) := by
  obtain ⟨t, ht, hvalue, _, _⟩ := writeCode_exec k xs value s hk.le h0 h1 h2
  refine ⟨t, ht, ?_⟩
  simpa only [List.set_eq_take_append_cons_drop, if_pos hk] using hvalue

theorem writeCode_append_exec (xs : List Data) (value : Data) (s : Store 5)
    (h0 : s 0 = Data.unary xs.length) (h1 : s 1 = Data.list xs) (h2 : s 2 = value) :
    ∃ t, Exec writeCode s t (14 * xs.length + 9) ∧ t 1 = Data.list (xs ++ [value]) := by
  obtain ⟨t, ht, hvalue, _, _⟩ := writeCode_exec xs.length xs value s le_rfl h0 h1 h2
  refine ⟨t, ht, ?_⟩
  simpa [List.drop_eq_nil_of_le (show xs.length ≤ xs.length + 1 by omega)] using hvalue

end GeneralizedSorting.Machine
