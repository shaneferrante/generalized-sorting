import GeneralizedSorting.MachineMatrixScan

namespace GeneralizedSorting.Machine
theorem matrixColumn_ofFn (f : ℕ → ℕ → Bool) (b n : ℕ) :
    matrixColumn f b n = List.ofFn (fun a : Fin n => Data.bit (f a.val b)) := by
  induction n with
  | zero => simp [matrixColumn]
  | succ n ih =>
    rw [matrixColumn,List.ofFn_succ']
    simpa only [List.concat_eq_append,Fin.coe_castSucc,Fin.val_last] using congrArg (fun xs => xs ++ [Data.bit (f n b)]) ih

theorem matrixRows_ofFn (f : ℕ → ℕ → Bool) (N n : ℕ) :
    matrixRows f N n = List.ofFn (fun b : Fin n => Data.list (matrixColumn f b.val N)) := by
  induction n with
  | zero => simp [matrixRows]
  | succ n ih =>
    rw [matrixRows,List.ofFn_succ']
    simpa only [List.concat_eq_append,Fin.coe_castSucc,Fin.val_last] using congrArg (fun xs => xs ++ [Data.list (matrixColumn f n N)]) ih

theorem matrixColumnCount_sum (f : ℕ → ℕ → Bool) (b n : ℕ) :
    matrixColumnCount f b n = ∑ a : Fin n, if f a.val b then 1 else 0 := by
  induction n with
  | zero => simp [matrixColumnCount]
  | succ n ih =>
    rw [matrixColumnCount,Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc,Fin.val_last,ih]

theorem matrixCount_sum (f : ℕ → ℕ → Bool) (N n : ℕ) :
    matrixCount f N n = ∑ b : Fin n, ∑ a : Fin N, if f a.val b.val then 1 else 0 := by
  induction n with
  | zero => simp [matrixCount]
  | succ n ih =>
    rw [matrixCount,Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc,Fin.val_last,ih,matrixColumnCount_sum]

def matrixSetBit {N : ℕ} (S : Finset (Fin N × Fin N)) (a b : ℕ) : Bool :=
  if h : a < N ∧ b < N then decide ((⟨a,h.1⟩,⟨b,h.2⟩) ∈ S) else false

@[simp] theorem matrixSetBit_fin {N : ℕ} (S : Finset (Fin N × Fin N)) (a b : Fin N) :
    matrixSetBit S a.val b.val = decide ((a,b)∈S) := by simp [matrixSetBit,a.isLt,b.isLt]

theorem matrixRows_set {N : ℕ} (S : Finset (Fin N × Fin N)) :
    Data.list (matrixRows (matrixSetBit S) N N) = columnsData (directedColumns S) := by
  simp [matrixRows_ofFn,matrixColumn_ofFn,columnsData,directedColumns,columnBits,
    List.finRange,List.map_ofFn,Function.comp_def]

theorem matrixCount_set {N : ℕ} (S : Finset (Fin N × Fin N)) :
    matrixCount (matrixSetBit S) N N = S.card := by
  rw [matrixCount_sum,Finset.sum_comm]
  have hs : (∑ e : Fin N × Fin N, if e ∈ S then 1 else 0) = S.card := by simp
  rw [Fintype.sum_prod_type] at hs
  simpa only [matrixSetBit_fin,decide_eq_true_eq] using hs

theorem matrixScanSet_exec {code : Code 48} {N bound : ℕ} {S : Finset (Fin N × Fin N)}
    {base : Store 48} (spec : MatrixKernelSpec code N bound (matrixSetBit S) base)
    (s : Store 64) (hctx : MatrixContext base (s ∘ matrixScanRegisters)) (h49 : s 49 = Data.unary N) :
    ∃ out cost, Exec (matrixScanCode code) s out cost ∧ cost ≤ matrixScanBudget N bound ∧
      out 51 = columnsData (directedColumns S) ∧ out 52 = Data.unary S.card := by
  obtain ⟨out,c,he,hc,h51,h52⟩ := matrixScanCode_exec spec s hctx h49
  exact ⟨out,c,he,hc,h51.trans (matrixRows_set S),by simpa only [matrixCount_set] using h52⟩

end GeneralizedSorting.Machine
