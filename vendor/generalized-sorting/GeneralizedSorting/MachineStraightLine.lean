import GeneralizedSorting.RandomBlockRename

namespace GeneralizedSorting.Machine

/-- A finite list of primitive operations, each charged separately. -/
def opsCode {R : ℕ} : List (Op R) → Code R
  | [] => .skip
  | op :: rest => .seq (.op op) (opsCode rest)

def opsRun {R : ℕ} : List (Op R) → Store R → Store R
  | [], s => s
  | op :: rest, s => opsRun rest (op.apply s)

theorem opsCode_exec {R : ℕ} (ops : List (Op R)) (s : Store R) :
    Exec (opsCode ops) s (opsRun ops s) (2 * ops.length + 1) := by
  induction ops generalizing s with
  | nil => exact Exec.skip s
  | cons op rest ih =>
    have he := Exec.seq (Exec.op op s) (ih (op.apply s))
    convert he using 1
    simp
    omega

/-- A block embedded in the initial registers cannot change the upper bank. -/
theorem castLE_not_mem_writes {R S : ℕ} (hRS : R ≤ S) (code : Code R)
    (r : Fin S) (hr : R ≤ r.val) : r ∉ (code.rename (Fin.castLE hRS)).writes := by
  rw [Code.rename_writes]
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  have hv := congrArg Fin.val hi
  have hil := i.isLt
  change i.val = r.val at hv
  omega

end GeneralizedSorting.Machine

namespace GeneralizedSorting.RandomRAM

theorem castLE_not_mem_writes {R S : ℕ} (hRS : R ≤ S) (code : Block R)
    (r : Fin S) (hr : R ≤ r.val) : r ∉ (code.rename (Fin.castLE hRS)).writes := by
  rw [Block.rename_writes]
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  have hv := congrArg Fin.val hi
  have hil := i.isLt
  change i.val = r.val at hv
  omega

end GeneralizedSorting.RandomRAM
