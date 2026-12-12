import GeneralizedSorting.MachineEquality
import GeneralizedSorting.MachineAdjacentUpdate
import GeneralizedSorting.MachinePacking

namespace GeneralizedSorting.Machine
def predicateMatrixRegisters : Fin 18 → Fin 48 := Fin.castLE (by decide)
theorem predicateMatrixRegisters_injective : Function.Injective predicateMatrixRegisters := by decide

def matrixReadCode (matrix row col dst : Fin 48) : Code 48 :=
  .seq (opsCode [.copy 8 matrix,.copy 13 row,.copy 14 col])
    (.seq (adjacentArc.rename predicateMatrixRegisters) (opsCode [.copy dst 17]))

theorem matrixReadCode_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (a b : Fin N)
    (matrix row col dst : Fin 48) (hrow : 18 ≤ row.val) (hcol : 18 ≤ col.val) (s : Store 48)
    (hm : s matrix = columnsData (directedColumns Q)) (hr : s row = Data.unary a.val) (hc : s col = Data.unary b.val) :
    ∃ out, Exec (matrixReadCode matrix row col dst) s out (4*a.val+4*b.val+31) ∧
      out dst = Data.bit (decide ((a,b) ∈ Q)) := by
  have hr8 : row ≠ 8 := by intro h; subst row; contradiction
  have hc8 : col ≠ 8 := by intro h; subst col; contradiction
  have hc13 : col ≠ 13 := by intro h; subst col; contradiction
  let t := opsRun [.copy (8 : Fin 48) matrix,.copy 13 row,.copy 14 col] s
  have ht := opsCode_exec [.copy (8 : Fin 48) matrix,.copy 13 row,.copy 14 col] s
  obtain ⟨small,hsmall,hsmall17⟩ := adjacentArc_exec Q a b (t ∘ predicateMatrixRegisters)
    (by simp [t,opsRun,Op.apply,predicateMatrixRegisters,hm])
    (by simp [t,opsRun,Op.apply,predicateMatrixRegisters,hr,hr8])
    (by simp [t,opsRun,Op.apply,predicateMatrixRegisters,hc,hc8,hc13])
  obtain ⟨mid,he,hp⟩ := hsmall.rename predicateMatrixRegisters predicateMatrixRegisters_injective t rfl
  have hm17 : mid 17 = Data.bit (decide ((a,b) ∈ Q)) := (congrFun hp 17).trans hsmall17
  let out := opsRun [.copy dst 17] mid
  refine ⟨out,?_,by simp [out,opsRun,Op.apply,hm17]⟩
  have hh := Exec.seq ht (Exec.seq he (opsCode_exec [.copy dst 17] mid))
  convert hh using 1
  simp
  omega

def predicateEqualityRegisters : Fin 4 → Fin 48 := Fin.castLE (by decide)
theorem predicateEqualityRegisters_injective : Function.Injective predicateEqualityRegisters := by decide

def equalityReadCode (x y dst : Fin 48) : Code 48 := .seq (opsCode [.copy 0 x,.copy 1 y])
  (.seq (equalityCode.rename predicateEqualityRegisters) (opsCode [.copy dst 2]))

theorem equalityReadCode_exec (a b : ℕ) (x y dst : Fin 48) (hy : 4 ≤ y.val) (s : Store 48)
    (hx : s x = Data.unary a) (hyv : s y = Data.unary b) :
    ∃ out cost, Exec (equalityReadCode x y dst) s out cost ∧ cost ≤ 7*a+20 ∧ out dst = Data.bit (decide (a=b)) := by
  have hy0 : y ≠ 0 := by intro h; subst y; contradiction
  let t := opsRun [.copy (0 : Fin 48) x,.copy 1 y] s
  have ht := opsCode_exec [.copy (0 : Fin 48) x,.copy 1 y] s
  obtain ⟨small,cost,hsmall,hcost,hsmall2⟩ := equalityCode_exec a b (t ∘ predicateEqualityRegisters)
    (by simp [t,opsRun,Op.apply,predicateEqualityRegisters,hx])
    (by simp [t,opsRun,Op.apply,predicateEqualityRegisters,hyv,hy0])
  obtain ⟨mid,he,hp⟩ := hsmall.rename predicateEqualityRegisters predicateEqualityRegisters_injective t rfl
  have hm2 : mid 2 = Data.bit (decide (a=b)) := (congrFun hp 2).trans hsmall2
  let out := opsRun [.copy dst 2] mid
  refine ⟨out,cost+10,?_,by omega,by simp [out,opsRun,Op.apply,hm2]⟩
  have hh := Exec.seq ht (Exec.seq he (opsCode_exec [.copy dst 2] mid))
  convert hh using 1
  simp
  omega

/-- Preserve an accumulated truth flag exactly when the tested bit matches. -/
def requireBitCode {R : ℕ} (r dst : Fin R) (expected : Bool) : Code R :=
  if expected then .branch r (.op (.clear dst)) .skip else .branch r .skip (.op (.clear dst))

theorem requireBitCode_exec {R : ℕ} (r dst : Fin R) (expected value acc : Bool) (s : Store R)
    (hr : s r = Data.bit value) (hd : s dst = Data.bit acc) :
    ∃ out, Exec (requireBitCode r dst expected) s out 2 ∧ out dst = Data.bit (acc && (value == expected)) := by
  cases expected <;> cases value
  · exact ⟨s,Exec.branch_nil hr (Exec.skip s),by simpa using hd⟩
  · exact ⟨(Op.clear dst).apply s,Exec.branch_pair hr (Exec.op (.clear dst) s),by simp [Op.apply,Data.bit]⟩
  · exact ⟨(Op.clear dst).apply s,Exec.branch_nil hr (Exec.op (.clear dst) s),by simp [Op.apply,Data.bit]⟩
  · exact ⟨s,Exec.branch_pair hr (Exec.skip s),by simpa using hd⟩

def requireBitsCode {R : ℕ} (dst : Fin R) : List (Fin R × Bool) → Code R
  | [] => .skip
  | (r,expected)::rest => .seq (requireBitCode r dst expected) (requireBitsCode dst rest)

theorem requireBitsCode_exec {R : ℕ} (dst : Fin R) (entries : List (Fin R × Bool × Bool))
    (acc : Bool) (s : Store R)
    (hin : ∀ item ∈ entries, s item.1 = Data.bit item.2.1)
    (hne : ∀ item ∈ entries, item.1 ≠ dst) (hd : s dst = Data.bit acc) :
    ∃ out, Exec (requireBitsCode dst (entries.map (fun e => (e.1,e.2.2)))) s out (3*entries.length+1) ∧
      out dst = Data.bit (acc && entries.all (fun e => e.2.1 == e.2.2)) := by
  induction entries generalizing acc s with
  | nil => exact ⟨s,Exec.skip s,by simpa using hd⟩
  | cons item rest ih =>
    rcases item with ⟨r,value,expected⟩
    obtain ⟨mid,he,hm⟩ := requireBitCode_exec r dst expected value acc s (hin (r,value,expected) (by simp)) hd
    have hin' : ∀ item ∈ rest, mid item.1 = Data.bit item.2.1 := by
      intro item hi
      apply (he.frame item.1 ?_).trans (hin item (by simp [hi]))
      have hn := hne item (by simp [hi])
      cases expected <;> simpa [requireBitCode,Code.writes,Op.destination] using hn
    obtain ⟨out,ho,hov⟩ := ih (acc && (value == expected)) mid hin' (fun item hi => hne item (by simp [hi])) hm
    refine ⟨out,?_,?_⟩
    · have hh := Exec.seq he ho
      simpa [requireBitsCode,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
    · simpa [Bool.and_assoc] using hov

end GeneralizedSorting.Machine
