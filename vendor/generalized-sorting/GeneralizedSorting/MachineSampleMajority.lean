import GeneralizedSorting.MachineSampleVotes

namespace GeneralizedSorting.Machine

def voteAddRegisters : Fin 3 → Fin 12 := Fin.castLE (by decide)
def voteCompareRegisters : Fin 4 → Fin 12 := Fin.castLE (by decide)
theorem voteAddRegisters_injective : Function.Injective voteAddRegisters := by decide
theorem voteCompareRegisters_injective : Function.Injective voteCompareRegisters := by decide

def doubleVotesCode : Code 12 := .seq (.op (.copy 0 9))
  (.seq (.op (.copy 1 9)) (addCode.rename voteAddRegisters))

theorem doubleVotesCode_exec (votes : ℕ) (s : Store 12) (h9 : s 9 = Data.unary votes) :
    ∃ out, Exec doubleVotesCode s out (4 * votes + 7) ∧ out 1 = Data.unary (2 * votes) := by
  let a := (Op.copy (0 : Fin 12) 9).apply s
  let b := (Op.copy (1 : Fin 12) 9).apply a
  obtain ⟨small, he, _, ho1⟩ := addCode_exec votes votes (b ∘ voteAddRegisters)
    (by simp [b, a, Op.apply, voteAddRegisters, h9])
    (by simp [b, a, Op.apply, voteAddRegisters, h9])
  obtain ⟨out, hr, hp⟩ := he.rename voteAddRegisters voteAddRegisters_injective b rfl
  refine ⟨out, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 0 9) s) (Exec.seq (Exec.op (.copy 1 9) a) hr)
    convert hh using 1
    omega
  · simpa only [two_mul] using (congrFun hp 1).trans ho1

def voteNotCode : Code 12 := .branch 2 (.op (.pair 2 3 3)) (.op (.clear 2))
theorem voteNotCode_exec (flag : Bool) (s : Store 12) (h2 : s 2 = Data.bit flag) (h3 : s 3 = .nil) :
    ∃ out, Exec voteNotCode s out 2 ∧ out 2 = Data.bit (!flag) := by
  cases flag with
  | false =>
    refine ⟨(Op.pair 2 3 3).apply s, Exec.branch_nil h2 (Exec.op (.pair 2 3 3) s), ?_⟩
    simp [Op.apply, h3, Data.bit]
  | true =>
    refine ⟨(Op.clear 2).apply s, Exec.branch_pair h2 (Exec.op (.clear 2) s), ?_⟩
    simp [Op.apply, Data.bit]

/-- Exact integer majority. Ties are true, including an empty sample list. -/
def voteMajorityCode : Code 12 := .seq doubleVotesCode (.seq (.op (.copy 0 1))
  (.seq (.op (.copy 1 10)) (.seq (compareCode.rename voteCompareRegisters) voteNotCode)))

theorem voteMajorityCode_exec (votes count : ℕ) (s : Store 12)
    (h9 : s 9 = Data.unary votes) (h10 : s 10 = Data.unary count) :
    ∃ out c, Exec voteMajorityCode s out c ∧ c ≤ 14 * votes + 21 ∧
      out 2 = Data.bit (decide (count ≤ 2 * votes)) := by
  obtain ⟨a, ha, ha1⟩ := doubleVotesCode_exec votes s h9
  let b := (Op.copy (0 : Fin 12) 1).apply a
  let d := (Op.copy (1 : Fin 12) 10).apply b
  obtain ⟨small, c, he, hc, ho2, ho3⟩ := compareCode_exec (2 * votes) count (d ∘ voteCompareRegisters)
    (by simp [d, b, Op.apply, voteCompareRegisters, ha1])
    (by simpa [d, b, Op.apply, voteCompareRegisters] using (ha.frame 10 (by decide)).trans h10)
  obtain ⟨e, hr, hp⟩ := he.rename voteCompareRegisters voteCompareRegisters_injective d rfl
  obtain ⟨out, hf, ho⟩ := voteNotCode_exec (decide (2 * votes < count)) e
    ((congrFun hp 2).trans ho2) ((congrFun hp 3).trans ho3)
  refine ⟨out, 4 * votes + c + 15, ?_, by omega, ?_⟩
  · have hh := Exec.seq ha (Exec.seq (Exec.op (.copy 0 1) a)
      (Exec.seq (Exec.op (.copy 1 10) b) (Exec.seq hr hf)))
    convert hh using 1
    omega
  · simpa only [← decide_not, not_lt] using ho

def sampleMajorityCode : Code 12 := .seq sampleVotesCode voteMajorityCode

theorem sampleMajorityCode_exec {N : ℕ} {Q : Finset (Fin N × Fin N)} (xs : List (Extension Q))
    (u v : Fin N) (s : Store 12) (h5 : s 5 = Data.unary u.val) (h6 : s 6 = Data.unary v.val)
    (h8 : s 8 = RandomRAM.sampleListData xs) :
    ∃ out c, Exec sampleMajorityCode s out c ∧ c ≤ xs.length * (13 * N + 52) + 29 ∧
      out 2 = Data.bit (decide (xs.length ≤ 2 * sampleVoteCount xs u v)) := by
  obtain ⟨a, ca, ha, hca, ha9, ha10⟩ := sampleVotesCode_exec xs u v s h5 h6 h8
  obtain ⟨out, c, he, hc, ho⟩ := voteMajorityCode_exec (sampleVoteCount xs u v) xs.length a ha9 ha10
  refine ⟨out, 1 + ca + c, Exec.seq ha he, ?_, ho⟩
  have hb : sampleVoteCount xs u v ≤ xs.length := List.countP_le_length
  nlinarith

end GeneralizedSorting.Machine
