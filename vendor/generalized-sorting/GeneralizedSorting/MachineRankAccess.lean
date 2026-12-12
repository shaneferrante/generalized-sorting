import GeneralizedSorting.MachineRankInverse
import GeneralizedSorting.AdjacentSwap

namespace GeneralizedSorting.Machine

theorem rankValues_length {N : ℕ} (rank : Equiv.Perm (Fin N)) : (rankValues rank).length = N := by
  simp [rankValues]

theorem rankValues_lookup {N : ℕ} (rank : Equiv.Perm (Fin N)) (v : Fin N) :
    (rankValues rank)[v.val]?.getD .nil = Data.unary (rank v).val := by
  simp [rankValues, v.isLt]

theorem columnBits_lookup {N : ℕ} (Q : Finset (Fin N × Fin N)) (u v : Fin N) :
    ((columnBits Q v).map Data.bit)[u.val]?.getD .nil = Data.bit (decide ((u, v) ∈ Q)) := by
  simp [columnBits, u.isLt]

theorem directedColumns_lookup {N : ℕ} (Q : Finset (Fin N × Fin N)) (v : Fin N) :
    ((directedColumns Q).map (fun col => Data.list (col.map Data.bit)))[v.val]?.getD .nil =
      Data.list ((columnBits Q v).map Data.bit) := by
  simp [directedColumns, v.isLt]

/-- Two physical writes implement the rank permutation swap. -/
theorem rankValues_swap {N : ℕ} (rank : Equiv.Perm (Fin N)) (lo hi : Fin N) :
    ((rankValues rank).set (rank.symm lo).val (Data.unary hi.val)).set
      (rank.symm hi).val (Data.unary lo.val) = rankValues (rank.trans (Equiv.swap lo hi)) := by
  apply List.ext_getElem
  · simp [rankValues_length]
  · intro i hi1 hi2
    have hiN : i < N := by simpa [rankValues_length] using hi1
    let v : Fin N := ⟨i, hiN⟩
    have hvlo : i = (rank.symm lo).val ↔ rank v = lo := by
      constructor
      · intro h
        have he : v = rank.symm lo := Fin.ext h
        simp [he]
      · intro h
        exact congrArg Fin.val (rank.apply_eq_iff_eq_symm_apply.mp h)
    have hvhi : i = (rank.symm hi).val ↔ rank v = hi := by
      constructor
      · intro h
        have he : v = rank.symm hi := Fin.ext h
        simp [he]
      · intro h
        exact congrArg Fin.val (rank.apply_eq_iff_eq_symm_apply.mp h)
    simp only [List.getElem_set, rankValues, List.getElem_map, List.getElem_finRange,
      Equiv.trans_apply, Equiv.swap_apply_def]
    change (if (rank.symm hi).val = i then Data.unary lo.val else
      if (rank.symm lo).val = i then Data.unary hi.val else Data.unary (rank v).val) = _
    by_cases h1 : rank v = lo <;> by_cases h2 : rank v = hi <;>
      simp_all [eq_comm, v]

def adjacentLookupRegisters : Fin 3 → Fin 18 := Fin.castLE (by decide)
theorem adjacentLookupRegisters_injective : Function.Injective adjacentLookupRegisters := by decide

/-- Scratch0,1,2; copies the indexed data into dst. The table must avoid0. -/
def adjacentLookup (idx table dst : Fin 18) : Code 18 :=
  .seq (.op (.copy 0 idx)) (.seq (.op (.copy 1 table))
    (.seq (lookupCode.rename adjacentLookupRegisters) (.op (.copy dst 2))))

theorem adjacentLookup_exec (idx table dst : Fin 18) (k : ℕ) (xs : List Data) (s : Store 18)
    (ht0 : table ≠ 0) (hi : s idx = Data.unary k) (ht : s table = Data.list xs) :
    ∃ out, Exec (adjacentLookup idx table dst) s out (4 * k + 9) ∧
      out dst = xs[k]?.getD .nil := by
  let a := (Op.copy (0 : Fin 18) idx).apply s
  let b := (Op.copy (1 : Fin 18) table).apply a
  obtain ⟨small, he, ho, _, _⟩ := lookupCode_exec k xs (b ∘ adjacentLookupRegisters)
    (by simp [b, a, Op.apply, adjacentLookupRegisters, hi])
    (by simp [b, a, Op.apply, adjacentLookupRegisters, ht0, ht])
  obtain ⟨mid, hm, hp⟩ := he.rename adjacentLookupRegisters adjacentLookupRegisters_injective b rfl
  let out := (Op.copy dst (2 : Fin 18)).apply mid
  refine ⟨out, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 0 idx) s) (Exec.seq (Exec.op (.copy 1 table) a)
      (Exec.seq hm (Exec.op (.copy dst 2) mid)))
    convert hh using 1
    omega
  · simpa [out, Op.apply] using (congrFun hp 2).trans ho

end GeneralizedSorting.Machine
