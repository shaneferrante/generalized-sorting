import GeneralizedSorting.MachineLabelTable
import GeneralizedSorting.MachineArithmetic

namespace GeneralizedSorting.Machine

def boundaryRows (N : ℕ) : ℕ → ℕ → List Data
  | 0, _ => []
  | b + 1, k => List.replicate (boundaryWeight N k) (Data.unary k) ++ boundaryRows N b (k + 1)

theorem boundaryRows_range (N b k : ℕ) : boundaryRows N b k =
    (List.range' k b).flatMap (fun i => List.replicate (boundaryWeight N i) (Data.unary i)) := by
  induction b generalizing k with
  | zero => simp [boundaryRows]
  | succ b ih => simp [boundaryRows, List.range'_succ, ih]

theorem boundaryRows_table (N : ℕ) : boundaryRows N (N - 1) 0 = boundaryTable N := by
  simp [boundaryRows_range, boundaryTable, List.range'_eq_map_range]

theorem boundaryWeight_le_square (N k : ℕ) : boundaryWeight N k ≤ N ^ 2 := by
  by_cases hk : k + 1 ≤ N
  · have hh := Nat.mul_le_mul hk (Nat.sub_le N (k + 1))
    simpa only [boundaryWeight, pow_two] using hh
  · simp [boundaryWeight, Nat.sub_eq_zero_of_le (by omega : N ≤ k + 1)]

theorem boundaryRows_length (N b k : ℕ) : (boundaryRows N b k).length ≤ b * N ^ 2 := by
  induction b generalizing k with
  | zero => simp [boundaryRows]
  | succ b ih =>
    have hw := boundaryWeight_le_square N k
    have hh := ih (k + 1)
    simp only [boundaryRows, List.length_append, List.length_replicate]
    nlinarith

/-- Push copies of value7 onto reversed accumulator9, consuming unary count2. -/
def boundaryPushBody : Code 12 := .seq (.op (.pair 9 7 9)) (.op (.right 2 2))
def boundaryPushLoop : Code 12 := .loop 2 boundaryPushBody

theorem boundaryPushLoop_exec (n : ℕ) (value : Data) (acc : List Data) (s : Store 12)
    (h2 : s 2 = Data.unary n) (h7 : s 7 = value) (h9 : s 9 = Data.list acc) :
    ∃ out, Exec boundaryPushLoop s out (4 * n + 1) ∧ out 2 = .nil ∧
      out 9 = Data.list (List.replicate n value ++ acc) := by
  induction n generalizing acc s with
  | zero => exact ⟨s, Exec.loop_nil h2, h2, by simpa using h9⟩
  | succ n ih =>
    let a := (Op.pair (9 : Fin 12) 7 9).apply s
    let b := (Op.right (2 : Fin 12) 2).apply a
    obtain ⟨out, ho, ho2, ho9⟩ := ih (value :: acc) b
      (by simp [b, a, Op.apply, h2, Data.unary, Data.right])
      (by simpa [b, a, Op.apply] using h7) (by simp [b, a, Op.apply, h7, h9, Data.list])
    refine ⟨out, ?_, ho2, ?_⟩
    · have hh := Exec.loop_pair (by simpa only [Data.unary] using h2)
        (Exec.seq (Exec.op (.pair 9 7 9) s) (Exec.op (.right 2 2) a)) ho
      convert hh using 1
      omega
    · simpa [List.replicate_succ', List.append_assoc] using ho9

end GeneralizedSorting.Machine
