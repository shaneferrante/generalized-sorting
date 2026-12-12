import GeneralizedSorting.MachineSampleMajority
import GeneralizedSorting.BalancedPrediction

namespace GeneralizedSorting.Machine

theorem sampleVoteCount_ofFn {N count : ℕ} {Q : Finset (Fin N × Fin N)}
    (samples : Fin count → Extension Q) (u v : Fin N) :
    sampleVoteCount (List.ofFn samples) u v =
      (Finset.univ.filter (fun i => (samples i).val u < (samples i).val v)).card := by
  have hc : ∀ xs : List (Extension Q), sampleVoteCount xs u v =
      (xs.map (fun x => if x.val u < x.val v then (1 : ℕ) else 0)).sum := by
    intro xs
    induction xs with
    | nil => simp [sampleVoteCount]
    | cons x xs ih => simp [sampleVoteCount, List.countP_cons] at ih ⊢; omega
  rw [hc]
  simp [List.map_ofFn, List.sum_ofFn, Finset.sum_boole]

def listPairMajority {N : ℕ} {Q : Finset (Fin N × Fin N)}
    (xs : List (Extension Q)) (u v : Fin N) : Bool := decide (xs.length ≤ 2 * sampleVoteCount xs u v)

theorem listPairMajority_ofFn {N count : ℕ} {Q : Finset (Fin N × Fin N)}
    (samples : Fin count → Extension Q) (u v : Fin N) :
    listPairMajority (List.ofFn samples) u v = pairMajority samples (u, v) := by
  simp [listPairMajority, sampleVoteCount_ofFn, pairMajority]

def listPredictsBefore {N : ℕ} {Q : Finset (Fin N × Fin N)}
    (xs : List (Extension Q)) (u v : Fin N) : Bool :=
  if u = v then false else if u < v then listPairMajority xs u v else !(listPairMajority xs v u)

theorem listPredictsBefore_ofFn {N count : ℕ} {Q : Finset (Fin N × Fin N)}
    (samples : Fin count → Extension Q) (u v : Fin N) :
    listPredictsBefore (List.ofFn samples) u v = predictsBefore samples u v := by
  simp only [listPredictsBefore, predictsBefore, listPairMajority_ofFn]

theorem sampleMajorityCode_refines {N count : ℕ} {Q : Finset (Fin N × Fin N)}
    (samples : Fin count → Extension Q) (u v : Fin N) (s : Store 12)
    (h5 : s 5 = Data.unary u.val) (h6 : s 6 = Data.unary v.val)
    (h8 : s 8 = RandomRAM.sampleListData (List.ofFn samples)) :
    ∃ out c, Exec sampleMajorityCode s out c ∧ c ≤ count * (13 * N + 52) + 29 ∧
      out 2 = Data.bit (pairMajority samples (u, v)) := by
  simpa [sampleVoteCount_ofFn, pairMajority] using sampleMajorityCode_exec (List.ofFn samples) u v s h5 h6 h8

end GeneralizedSorting.Machine
