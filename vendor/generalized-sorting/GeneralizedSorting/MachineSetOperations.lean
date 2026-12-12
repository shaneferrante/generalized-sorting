import GeneralizedSorting.MachineMatrixSet
import GeneralizedSorting.MachinePredicateTools

namespace GeneralizedSorting.Machine
inductive MatrixSetOperation where
  | union | inter | diff
  deriving DecidableEq, Repr

def MatrixSetOperation.result {N : ℕ} : MatrixSetOperation → Finset (Fin N × Fin N) → Finset (Fin N × Fin N) → Finset (Fin N × Fin N)
  | .union,P,Q => P ∪ Q
  | .inter,P,Q => P ∩ Q
  | .diff,P,Q => P \ Q

def MatrixSetOperation.accept : MatrixSetOperation → Code 48
  | .union => .branch 24 (.op (.copy 46 25)) (.op (.copy 46 24))
  | .inter => .branch 24 (.op (.clear 46)) (.op (.copy 46 25))
  | .diff => .branch 25 (.op (.copy 46 24)) (.op (.clear 46))

theorem MatrixSetOperation.accept_exec (op : MatrixSetOperation) (a b : Bool) (s : Store 48)
    (h24 : s 24 = Data.bit a) (h25 : s 25 = Data.bit b) :
    ∃ out, Exec op.accept s out 2 ∧
      out 46 = Data.bit (match op with | .union => a || b | .inter => a && b | .diff => a && !b) := by
  cases op <;> cases a <;> cases b
  all_goals first
    | refine ⟨_,Exec.branch_nil h24 (Exec.op _ _),?_⟩
    | refine ⟨_,Exec.branch_pair h24 (Exec.op _ _),?_⟩
    | refine ⟨_,Exec.branch_nil h25 (Exec.op _ _),?_⟩
    | refine ⟨_,Exec.branch_pair h25 (Exec.op _ _),?_⟩
  all_goals simp [Op.apply,h24,h25,Data.bit]

def matrixSetPredicateCode (op : MatrixSetOperation) : Code 48 :=
  .seq (matrixReadCode 40 44 45 24) (.seq (matrixReadCode 41 44 45 25) op.accept)

theorem matrixSetPredicateCode_exec {N : ℕ} (op : MatrixSetOperation) (P Q : Finset (Fin N × Fin N))
    (a b : Fin N) (s : Store 48) (h40 : s 40 = columnsData (directedColumns P))
    (h41 : s 41 = columnsData (directedColumns Q)) (h44 : s 44 = Data.unary a.val) (h45 : s 45 = Data.unary b.val) :
    ∃ out cost, Exec (matrixSetPredicateCode op) s out cost ∧ cost ≤ 16*N+66 ∧
      out 46 = Data.bit (decide ((a,b) ∈ op.result P Q)) := by
  obtain ⟨mid,h1,h24⟩ := matrixReadCode_exec P a b 40 44 45 24 (by decide) (by decide) s h40 h44 h45
  obtain ⟨mid',h2,h25⟩ := matrixReadCode_exec Q a b 41 44 45 25 (by decide) (by decide) mid
    ((h1.frame 41 (by decide)).trans h41) ((h1.frame 44 (by decide)).trans h44) ((h1.frame 45 (by decide)).trans h45)
  obtain ⟨out,h3,ho⟩ := op.accept_exec _ _ mid' ((h2.frame 24 (by decide)).trans h24) h25
  refine ⟨out,8*a.val+8*b.val+66,?_,by have ha:=a.isLt; have hb:=b.isLt; omega,?_⟩
  · have he := Exec.seq h1 (Exec.seq h2 h3)
    convert he using 1
    omega
  · cases op <;> simpa [MatrixSetOperation.result] using ho

theorem matrixSetKernel {N : ℕ} (op : MatrixSetOperation) (P Q : Finset (Fin N × Fin N))
    (base : Store 48) (h40 : base 40 = columnsData (directedColumns P))
    (h41 : base 41 = columnsData (directedColumns Q)) :
    MatrixKernelSpec (matrixSetPredicateCode op) N (16*N+66) (matrixSetBit (op.result P Q)) base := by
  refine ⟨?_,?_⟩
  · intro r hr
    simp only [matrixKernelFixed,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> cases op <;> decide
  · intro a b ha hb s hctx h44 h45
    obtain ⟨out,c,he,hc,ho⟩ := matrixSetPredicateCode_exec op P Q ⟨a,ha⟩ ⟨b,hb⟩ s
      ((hctx 40 (by decide)).trans h40) ((hctx 41 (by decide)).trans h41) h44 h45
    exact ⟨out,c,he,hc,by simpa [matrixSetBit,ha,hb] using ho⟩

def matrixSetCode (op : MatrixSetOperation) : Code 64 := matrixScanCode (matrixSetPredicateCode op)

theorem matrixSetCode_exec {N : ℕ} (op : MatrixSetOperation) (P Q : Finset (Fin N × Fin N))
    (s : Store 64) (h40 : s 40 = columnsData (directedColumns P))
    (h41 : s 41 = columnsData (directedColumns Q)) (h49 : s 49 = Data.unary N) :
    ∃ out cost, Exec (matrixSetCode op) s out cost ∧ cost ≤ matrixScanBudget N (16*N+66) ∧
      out 51 = columnsData (directedColumns (op.result P Q)) ∧ out 52 = Data.unary (op.result P Q).card :=
  matrixScanSet_exec (matrixSetKernel op P Q (s ∘ matrixScanRegisters) h40 h41) s (fun _ _ => rfl) h49

end GeneralizedSorting.Machine
