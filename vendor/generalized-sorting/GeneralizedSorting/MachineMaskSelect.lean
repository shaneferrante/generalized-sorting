import GeneralizedSorting.MachineGraphAccess
import GeneralizedSorting.MachineWrite
import GeneralizedSorting.RandomBlockRename
import GeneralizedSorting.SubsetTest

namespace GeneralizedSorting.Machine

def selectedData : List (Bool × Data) → List Data
  | [] => []
  | (b, x) :: rest => if b then x :: selectedData rest else selectedData rest

theorem selectedData_length (entries : List (Bool × Data)) : (selectedData entries).length ≤ entries.length := by
  induction entries with
  | nil => simp [selectedData]
  | cons entry rest ih =>
    rcases entry with ⟨b, x⟩
    cases b <;> simp_all [selectedData]
    omega

/-- Data cursor0, mask cursor1, reversed result2, temporaries3/4, count5,nil6. -/
def maskSelectBody : Code 8 := .seq (.op (.left 3 0)) (.seq (.op (.left 4 1))
  (.seq (.op (.right 0 0)) (.seq (.op (.right 1 1))
    (.branch 4 .skip (.seq (.op (.pair 2 3 2)) (.op (.pair 5 6 5)))))))
def maskSelectLoop : Code 8 := .loop 0 maskSelectBody

theorem maskSelectBody_exec (b : Bool) (x : Data) (rest : List (Bool × Data)) (acc : List Data) (k : ℕ)
    (s : Store 8) (h0 : s 0 = Data.list (x :: rest.map Prod.snd))
    (h1 : s 1 = Data.list (Data.bit b :: rest.map (fun p => Data.bit p.1)))
    (h2 : s 2 = Data.list acc) (h5 : s 5 = Data.unary k) (h6 : s 6 = .nil) :
    ∃ out cost, Exec maskSelectBody s out cost ∧ cost ≤ 12 ∧
      out 0 = Data.list (rest.map Prod.snd) ∧ out 1 = Data.list (rest.map (fun p => Data.bit p.1)) ∧
      out 2 = Data.list (if b then x :: acc else acc) ∧
      out 5 = Data.unary (k + if b then 1 else 0) := by
  let a := (Op.left (3 : Fin 8) 0).apply s
  let c := (Op.left (4 : Fin 8) 1).apply a
  let d := (Op.right (0 : Fin 8) 0).apply c
  let e := (Op.right (1 : Fin 8) 1).apply d
  have he0 : e 0 = Data.list (rest.map Prod.snd) := by simp [e, d, c, a, Op.apply, h0, Data.list, Data.right]
  have he1 : e 1 = Data.list (rest.map (fun p => Data.bit p.1)) := by simp [e, d, c, a, Op.apply, h1, Data.list, Data.right]
  have he2 : e 2 = Data.list acc := by simpa [e, d, c, a, Op.apply] using h2
  have he3 : e 3 = x := by simp [e, d, c, a, Op.apply, h0, Data.list, Data.left]
  have he4 : e 4 = Data.bit b := by simp [e, d, c, a, Op.apply, h1, Data.list, Data.left]
  have he5 : e 5 = Data.unary k := by simpa [e, d, c, a, Op.apply] using h5
  have he6 : e 6 = .nil := by simpa [e, d, c, a, Op.apply] using h6
  cases b with
  | false =>
    refine ⟨e, 10, ?_, by decide, he0, he1, he2, by simpa using he5⟩
    exact Exec.seq (Exec.op (.left 3 0) s) (Exec.seq (Exec.op (.left 4 1) a)
      (Exec.seq (Exec.op (.right 0 0) c) (Exec.seq (Exec.op (.right 1 1) d) (Exec.branch_nil he4 (Exec.skip e)))))
  | true =>
    let f := (Op.pair (2 : Fin 8) 3 2).apply e
    let out := (Op.pair (5 : Fin 8) 6 5).apply f
    refine ⟨out, 12, ?_, by decide, ?_, ?_, ?_, ?_⟩
    · exact Exec.seq (Exec.op (.left 3 0) s) (Exec.seq (Exec.op (.left 4 1) a)
        (Exec.seq (Exec.op (.right 0 0) c) (Exec.seq (Exec.op (.right 1 1) d)
          (Exec.branch_pair he4 (Exec.seq (Exec.op (.pair 2 3 2) e) (Exec.op (.pair 5 6 5) f))))))
    · simpa [out, f, Op.apply] using he0
    · simpa [out, f, Op.apply] using he1
    · simp [out, f, Op.apply, he3, he2, Data.list]
    · simp [out, f, Op.apply, he5, he6, Data.unary]

theorem maskSelectLoop_exec (entries : List (Bool × Data)) (acc : List Data) (k : ℕ)
    (s : Store 8) (h0 : s 0 = Data.list (entries.map Prod.snd))
    (h1 : s 1 = Data.list (entries.map (fun p => Data.bit p.1)))
    (h2 : s 2 = Data.list acc) (h5 : s 5 = Data.unary k) (h6 : s 6 = .nil) :
    ∃ out cost, Exec maskSelectLoop s out cost ∧ cost ≤ 13 * entries.length + 1 ∧
      out 2 = Data.list ((selectedData entries).reverse ++ acc) ∧
      out 5 = Data.unary (k + (selectedData entries).length) := by
  induction entries generalizing acc k s with
  | nil => exact ⟨s, 1, Exec.loop_nil h0, by simp, h2, by simpa [selectedData] using h5⟩
  | cons entry rest ih =>
    rcases entry with ⟨b, x⟩
    obtain ⟨mid, cb, hb, hcb, hm0, hm1, hm2, hm5⟩ := maskSelectBody_exec b x rest acc k s h0 h1 h2 h5 h6
    obtain ⟨out, ct, ht, hct, ho2, ho5⟩ := ih (if b then x :: acc else acc) (k + if b then 1 else 0)
      mid hm0 hm1 hm2 hm5 ((hb.frame 6 (by decide)).trans h6)
    refine ⟨out, 1 + cb + ct, Exec.loop_pair h0 hb ht, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · cases b <;> simpa [selectedData, List.reverse_cons, List.append_assoc] using ho2
    · cases b <;> simpa [selectedData, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ho5

def maskReverseRegisters : Fin 5 → Fin 8 := ![7, 2, 6, 0, 3]
theorem maskReverseRegisters_injective : Function.Injective maskReverseRegisters := by decide

def maskReverseCode : Code 8 := .seq (.op (.copy 0 2))
  (.seq (.op (.clear 2)) (restoreLoop.rename maskReverseRegisters))

theorem maskReverseCode_exec (xs : List Data) (s : Store 8) (h2 : s 2 = Data.list xs) :
    ∃ out, Exec maskReverseCode s out (6 * xs.length + 5) ∧ out 2 = Data.list xs.reverse := by
  let a := (Op.copy (0 : Fin 8) 2).apply s
  let b := (Op.clear (2 : Fin 8)).apply a
  obtain ⟨small, he, _, ho, _, _⟩ := restoreLoop_exec xs [] (b ∘ maskReverseRegisters)
    (by simp [b, a, Op.apply, maskReverseRegisters, h2])
    (by simp [b, Op.apply, maskReverseRegisters, Data.list])
  obtain ⟨out, hr, hp⟩ := he.rename maskReverseRegisters maskReverseRegisters_injective b rfl
  refine ⟨out, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 0 2) s) (Exec.seq (Exec.op (.clear 2) a) hr)
    convert hh using 1
    omega
  · simpa using (congrFun hp 1).trans ho

/-- Preserve the original order, and compute cardinality in unary. -/
def maskSelectCode : Code 8 := .seq (.op (.clear 2)) (.seq (.op (.clear 5))
  (.seq (.op (.clear 6)) (.seq maskSelectLoop maskReverseCode)))

theorem maskSelectCode_exec (entries : List (Bool × Data)) (s : Store 8)
    (h0 : s 0 = Data.list (entries.map Prod.snd)) (h1 : s 1 = Data.list (entries.map (fun p => Data.bit p.1))) :
    ∃ out cost, Exec maskSelectCode s out cost ∧ cost ≤ 19 * entries.length + 13 ∧
      out 2 = Data.list (selectedData entries) ∧ out 5 = Data.unary (selectedData entries).length := by
  let a := (Op.clear (2 : Fin 8)).apply s
  let b := (Op.clear (5 : Fin 8)).apply a
  let c := (Op.clear (6 : Fin 8)).apply b
  obtain ⟨mid, cl, hl, hcl, hm2, hm5⟩ := maskSelectLoop_exec entries [] 0 c
    (by simpa [c, b, a, Op.apply] using h0) (by simpa [c, b, a, Op.apply] using h1)
    rfl rfl rfl
  simp only [List.append_nil] at hm2
  obtain ⟨out, hr, ho2⟩ := maskReverseCode_exec _ mid hm2
  have hlen := selectedData_length entries
  refine ⟨out, cl + 6 * (selectedData entries).length + 12, ?_, by omega, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.clear 2) s) (Exec.seq (Exec.op (.clear 5) a)
      (Exec.seq (Exec.op (.clear 6) b) (Exec.seq hl hr)))
    convert hh using 1
    simp only [List.length_reverse]
    omega
  · simpa only [List.reverse_reverse] using ho2
  · simpa only [Nat.zero_add] using (hr.frame 5 (by decide)).trans hm5

theorem selectedData_map {α : Type*} (xs : List α) (keep : α → Bool) (data : α → Data) :
    selectedData (xs.map (fun x => (keep x, data x))) = (xs.filter keep).map data := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : keep x <;> simp [selectedData, hx, ih]

theorem subset_sorted_filter {m : ℕ} (S : Finset (Fin m)) :
    (List.finRange m).filter (fun i => decide (i ∈ S)) = S.sort (· ≤ ·) := by
  apply List.eq_of_perm_of_sorted (r := (· ≤ ·))
  · apply List.perm_of_nodup_nodup_toFinset_eq
    · exact (List.nodup_finRange m).filter _
    · exact S.sort_nodup _
    · ext i
      simp
  · exact (List.pairwise_le_finRange m).filter _
  · exact S.sort_sorted _

theorem selectedData_subset {m : ℕ} (S : Finset (Fin m)) (data : Fin m → Data) :
    selectedData (List.ofFn (fun i => (decide (i ∈ S), data i))) =
      List.ofFn (fun j => data (subsetIndex S j)) := by
  have hs : S.sort (· ≤ ·) = List.ofFn (subsetIndex S) := by
    simpa only [List.finRange, List.map_ofFn, Function.comp_def, subsetIndex] using
      (Finset.listMap_orderEmbOfFin_finRange S rfl).symm
  have hm := selectedData_map (List.finRange m) (fun i => decide (i ∈ S)) data
  simpa only [List.finRange, List.map_ofFn, Function.comp_def] using
    (hm.trans (congrArg (List.map data) ((subset_sorted_filter S).trans hs)))

theorem maskSelect_subset_exec {m : ℕ} (S : Finset (Fin m)) (data : Fin m → Data) (s : Store 8)
    (h0 : s 0 = Data.list (List.ofFn data))
    (h1 : s 1 = Data.list (List.ofFn (fun i => Data.bit (decide (i ∈ S))))) :
    ∃ out cost, Exec maskSelectCode s out cost ∧ cost ≤ 19 * m + 13 ∧
      out 2 = Data.list (List.ofFn (fun j => data (subsetIndex S j))) ∧ out 5 = Data.unary S.card := by
  obtain ⟨out, cost, he, hc, ho2, ho5⟩ := maskSelectCode_exec
    (List.ofFn (fun i => (decide (i ∈ S), data i))) s
    (by simpa only [List.map_ofFn, Function.comp_def] using h0)
    (by simpa only [List.map_ofFn, Function.comp_def] using h1)
  refine ⟨out, cost, he, by simpa using hc, ?_, ?_⟩
  · simpa only [selectedData_subset] using ho2
  · simpa only [selectedData_subset, List.length_ofFn] using ho5

end GeneralizedSorting.Machine
