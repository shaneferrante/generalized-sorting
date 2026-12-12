import GeneralizedSorting.MachineAdjacentLocate

namespace GeneralizedSorting.Machine

/-- Read the public Q column at b14 and then the row at a13; return bit17. -/
def adjacentArc : Code 18 := .seq (adjacentLookup 14 8 2) (adjacentLookup 13 2 17)

theorem adjacentArc_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (a b : Fin N) (s : Store 18)
    (h8 : s 8 = columnsData (directedColumns Q))
    (h13 : s 13 = Data.unary a.val) (h14 : s 14 = Data.unary b.val) :
    ∃ out, Exec adjacentArc s out (4 * a.val + 4 * b.val + 19) ∧
      out 17 = Data.bit (decide ((a, b) ∈ Q)) := by
  obtain ⟨mid, hm, hm2⟩ := adjacentLookup_exec 14 8 2 b.val
    ((directedColumns Q).map (fun col : List Bool => Data.list (col.map Data.bit))) s (by decide) h14
    (by simpa only [columnsData] using h8)
  rw [directedColumns_lookup] at hm2
  have hm13 := (hm.frame 13 (by decide)).trans h13
  obtain ⟨out, ho, ho17⟩ := adjacentLookup_exec 13 2 17 a.val
    ((columnBits Q b).map Data.bit) mid (by decide) hm13 hm2
  refine ⟨out, ?_, ho17.trans (columnBits_lookup Q a b)⟩
  have hh := Exec.seq hm ho
  convert hh using 1
  omega

def adjacentWriteRegisters : Fin 5 → Fin 18 := ![0, 9, 2, 3, 4]
theorem adjacentWriteRegisters_injective : Function.Injective adjacentWriteRegisters := by decide

/-- Write the value in reg value at unary address in reg idx, table9. -/
def adjacentWrite (idx value : Fin 18) : Code 18 :=
  .seq (.op (.copy 0 idx)) (.seq (.op (.copy 2 value)) (writeCode.rename adjacentWriteRegisters))

theorem adjacentWrite_exec (idx value : Fin 18) (k : ℕ) (table : List Data) (val : Data) (s : Store 18)
    (hv0 : value ≠ 0) (hk : k < table.length)
    (hi : s idx = Data.unary k) (h9 : s 9 = Data.list table) (hv : s value = val) :
    ∃ out, Exec (adjacentWrite idx value) s out (14 * k + 13) ∧
      out 9 = Data.list (table.set k val) := by
  let a := (Op.copy (0 : Fin 18) idx).apply s
  let b := (Op.copy (2 : Fin 18) value).apply a
  obtain ⟨small, he, ho⟩ := writeCode_set_exec k table val (b ∘ adjacentWriteRegisters) hk
    (by simp [b, a, Op.apply, adjacentWriteRegisters, hi])
    (by simpa [b, a, Op.apply, adjacentWriteRegisters] using h9)
    (by simp [b, a, Op.apply, adjacentWriteRegisters, hv0, hv])
  obtain ⟨out, hout, hp⟩ := he.rename adjacentWriteRegisters adjacentWriteRegisters_injective b rfl
  refine ⟨out, ?_, (congrFun hp 1).trans ho⟩
  have hh := Exec.seq (Exec.op (.copy 0 idx) s) (Exec.seq (Exec.op (.copy 2 value) a) hout)
  convert hh using 1
  omega

def adjacentWrites : Code 18 := .seq (adjacentWrite 13 15) (adjacentWrite 14 10)

theorem adjacentWrites_exec {N : ℕ} (rank : Equiv.Perm (Fin N)) (k : Fin (N - 1)) (s : Store 18)
    (h9 : s 9 = Data.list (rankValues rank)) (h10 : s 10 = Data.unary k.val)
    (h13 : s 13 = Data.unary (rank.symm ⟨k.val, by omega⟩).val)
    (h14 : s 14 = Data.unary (rank.symm ⟨k.val + 1, by omega⟩).val)
    (h15 : s 15 = Data.unary (k.val + 1)) :
    ∃ out c, Exec adjacentWrites s out c ∧ c ≤ 28 * N + 27 ∧
      out 9 = Data.list (rankValues (adjacentRankSwap k rank)) := by
  let lo : Fin N := ⟨k.val, by omega⟩
  let hi : Fin N := ⟨k.val + 1, by omega⟩
  obtain ⟨mid, hm, hm9⟩ := adjacentWrite_exec 13 15 (rank.symm lo).val (rankValues rank)
    (Data.unary hi.val) s (by decide) (by simp [rankValues_length]) h13 h9 h15
  have hm14 := (hm.frame 14 (by decide)).trans h14
  have hm10 := (hm.frame 10 (by decide)).trans h10
  obtain ⟨out, ho, ho9⟩ := adjacentWrite_exec 14 10 (rank.symm hi).val
    ((rankValues rank).set (rank.symm lo).val (Data.unary hi.val)) (Data.unary lo.val)
    mid (by decide) (by simp [rankValues_length]) hm14 hm9 hm10
  refine ⟨out, 14 * (rank.symm lo).val + 14 * (rank.symm hi).val + 27, ?_, ?_, ?_⟩
  · have hh := Exec.seq hm ho
    convert hh using 1
    omega
  · have ha := (rank.symm lo).isLt
    have hb := (rank.symm hi).isLt
    omega
  · simpa only [rankValues_swap, adjacentRankSwap] using ho9

end GeneralizedSorting.Machine
