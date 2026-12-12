import GeneralizedSorting.RamRepeatedSampler
import GeneralizedSorting.MachineRankComparison

namespace GeneralizedSorting.Machine

def sampleVoteCount {N : ℕ} {Q : Finset (Fin N × Fin N)} (xs : List (Extension Q)) (u v : Fin N) : ℕ :=
  xs.countP (fun x => decide (x.val u < x.val v))

def vote12Registers : Fin 8 → Fin 12 := Fin.castLE (by decide)
theorem vote12Registers_injective : Function.Injective vote12Registers := by decide

def voteIncrementCode : Code 12 := .branch 2 .skip (.op (.pair 9 11 9))

theorem voteIncrementCode_exec (flag : Bool) (votes : ℕ) (s : Store 12)
    (h2 : s 2 = Data.bit flag) (h9 : s 9 = Data.unary votes) (h11 : s 11 = .nil) :
    ∃ out, Exec voteIncrementCode s out 2 ∧ out 9 = Data.unary (votes + if flag then 1 else 0) := by
  cases flag with
  | false => exact ⟨s, Exec.branch_nil h2 (Exec.skip s), by simpa using h9⟩
  | true =>
    refine ⟨(Op.pair 9 11 9).apply s, Exec.branch_pair h2 (Exec.op (.pair 9 11 9) s), ?_⟩
    simp [Op.apply, h9, h11, Data.unary]

def sampleVoteBody : Code 12 := .seq (.op (.left 4 8))
  (.seq (rankBeforeCode.rename vote12Registers) (.seq voteIncrementCode
    (.seq (.op (.pair 10 11 10)) (.op (.right 8 8)))))
def sampleVoteLoop : Code 12 := .loop 8 sampleVoteBody

theorem sampleVoteBody_exec {N : ℕ} {Q : Finset (Fin N × Fin N)} (x : Extension Q)
    (xs : List (Extension Q)) (u v : Fin N) (votes count : ℕ) (s : Store 12)
    (h5 : s 5 = Data.unary u.val) (h6 : s 6 = Data.unary v.val)
    (h8 : s 8 = RandomRAM.sampleListData (x :: xs)) (h9 : s 9 = Data.unary votes)
    (h10 : s 10 = Data.unary count) (h11 : s 11 = .nil) :
    ∃ out c, Exec sampleVoteBody s out c ∧ c ≤ 13 * N + 37 ∧
      out 8 = RandomRAM.sampleListData xs ∧
      out 9 = Data.unary (votes + if x.val u < x.val v then 1 else 0) ∧
      out 10 = Data.unary (count + 1) := by
  let a := (Op.left (4 : Fin 12) 8).apply s
  obtain ⟨small, c, he, hc, ho2⟩ := rankBeforeCode_exec x.val u v (a ∘ vote12Registers)
    (by simp [a, Op.apply, vote12Registers, h8, RandomRAM.sampleListData, RandomRAM.sampleRankData, Data.list, Data.left])
    (by simp [a, Op.apply, vote12Registers, h5]) (by simp [a, Op.apply, vote12Registers, h6])
  obtain ⟨b, hb, hp⟩ := he.rename vote12Registers vote12Registers_injective a rfl
  obtain ⟨d, hd, hd9⟩ := voteIncrementCode_exec (decide (x.val u < x.val v)) votes b
    ((congrFun hp 2).trans ho2)
    (by simpa [a, Op.apply] using (hb.frame 9 (by decide)).trans h9)
    (by simpa [a, Op.apply] using (hb.frame 11 (by decide)).trans h11)
  have hd8 : d 8 = RandomRAM.sampleListData (x :: xs) := by
    simpa [a, Op.apply] using (hd.frame 8 (by decide)).trans ((hb.frame 8 (by decide)).trans h8)
  have hd10 : d 10 = Data.unary count := by
    simpa [a, Op.apply] using (hd.frame 10 (by decide)).trans ((hb.frame 10 (by decide)).trans h10)
  have hd11 : d 11 = .nil := by
    simpa [a, Op.apply] using (hd.frame 11 (by decide)).trans ((hb.frame 11 (by decide)).trans h11)
  let e := (Op.pair (10 : Fin 12) 11 10).apply d
  let out := (Op.right (8 : Fin 12) 8).apply e
  refine ⟨out, c + 9, ?_, by omega, ?_, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.left 4 8) s) (Exec.seq hb (Exec.seq hd
      (Exec.seq (Exec.op (.pair 10 11 10) d) (Exec.op (.right 8 8) e))))
    convert hh using 1
    omega
  · simp [out, e, Op.apply, hd8, RandomRAM.sampleListData, Data.list, Data.right]
  · simpa [out, e, Op.apply] using hd9
  · simp [out, e, Op.apply, hd10, hd11, Data.unary]

theorem sampleVoteLoop_exec {N : ℕ} {Q : Finset (Fin N × Fin N)} (xs : List (Extension Q))
    (u v : Fin N) (votes count : ℕ) (s : Store 12)
    (h5 : s 5 = Data.unary u.val) (h6 : s 6 = Data.unary v.val)
    (h8 : s 8 = RandomRAM.sampleListData xs) (h9 : s 9 = Data.unary votes)
    (h10 : s 10 = Data.unary count) (h11 : s 11 = .nil) :
    ∃ out c, Exec sampleVoteLoop s out c ∧ c ≤ xs.length * (13 * N + 38) + 1 ∧
      out 8 = .nil ∧ out 9 = Data.unary (votes + sampleVoteCount xs u v) ∧
      out 10 = Data.unary (count + xs.length) := by
  induction xs generalizing s votes count with
  | nil => exact ⟨s, 1, Exec.loop_nil h8, by simp, h8, by simpa [sampleVoteCount] using h9, by simpa using h10⟩
  | cons x xs ih =>
    obtain ⟨a, ca, ha, hca, ha8, ha9, ha10⟩ := sampleVoteBody_exec x xs u v votes count s h5 h6 h8 h9 h10 h11
    obtain ⟨out, c, he, hc, ho8, ho9, ho10⟩ := ih _ _ a
      ((ha.frame 5 (by decide)).trans h5) ((ha.frame 6 (by decide)).trans h6) ha8 ha9 ha10
      ((ha.frame 11 (by decide)).trans h11)
    refine ⟨out, 1 + ca + c, Exec.loop_pair h8 ha he, ?_, ho8, ?_, ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · simpa [sampleVoteCount, List.countP_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ho9
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ho10

/-- Input list8 and vertex indices5/6; exact unary vote and sample counts9/10.
The list is scanned with two charged rank lookups per entry. -/
def sampleVotesCode : Code 12 := .seq (.op (.clear 9)) (.seq (.op (.clear 10))
  (.seq (.op (.clear 11)) sampleVoteLoop))

theorem sampleVotesCode_exec {N : ℕ} {Q : Finset (Fin N × Fin N)} (xs : List (Extension Q))
    (u v : Fin N) (s : Store 12) (h5 : s 5 = Data.unary u.val) (h6 : s 6 = Data.unary v.val)
    (h8 : s 8 = RandomRAM.sampleListData xs) :
    ∃ out c, Exec sampleVotesCode s out c ∧ c ≤ xs.length * (13 * N + 38) + 7 ∧
      out 9 = Data.unary (sampleVoteCount xs u v) ∧ out 10 = Data.unary xs.length := by
  let a := (Op.clear (9 : Fin 12)).apply s
  let b := (Op.clear (10 : Fin 12)).apply a
  let d := (Op.clear (11 : Fin 12)).apply b
  obtain ⟨out, c, he, hc, _, ho9, ho10⟩ := sampleVoteLoop_exec xs u v 0 0 d
    (by simp [d, b, a, Op.apply, h5]) (by simp [d, b, a, Op.apply, h6])
    (by simp [d, b, a, Op.apply, h8]) (by simp [d, b, a, Op.apply, Data.unary])
    (by simp [d, b, Op.apply, Data.unary]) (by simp [d, Op.apply])
  refine ⟨out, c + 6, ?_, by omega, by simpa using ho9, by simpa using ho10⟩
  have hh := Exec.seq (Exec.op (.clear 9) s) (Exec.seq (Exec.op (.clear 10) a)
    (Exec.seq (Exec.op (.clear 11) b) he))
  convert hh using 1
  omega

end GeneralizedSorting.Machine
