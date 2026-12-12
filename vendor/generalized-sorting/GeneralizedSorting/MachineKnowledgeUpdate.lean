import GeneralizedSorting.MachineAdjacentUpdate
import GeneralizedSorting.RamArrayRun
import GeneralizedSorting.RamReadData
import GeneralizedSorting.MachinePacking
import GeneralizedSorting.MachineTopologicalHeap

namespace GeneralizedSorting.Machine

theorem columnBits_insert {N : ℕ} (Q : Finset (Fin N × Fin N)) (a b v : Fin N) :
    columnBits (insert (a, b) Q) v =
      if v = b then (columnBits Q v).set a.val true else columnBits Q v := by
  by_cases hv : v = b
  · subst v
    simp only [if_true]
    apply List.ext_getElem
    · simp [columnBits_length]
    · intro i hi hj
      have hiN : i < N := by simpa [columnBits_length] using hi
      simp [columnBits, List.getElem_set, Finset.mem_insert, Fin.ext_iff]
      by_cases he : i = a.val <;> simp_all [eq_comm]
  · simp [columnBits, hv, Prod.mk.injEq]

theorem directedColumns_insert {N : ℕ} (Q : Finset (Fin N × Fin N)) (a b : Fin N) :
    directedColumns (insert (a, b) Q) = (directedColumns Q).set b.val ((columnBits Q b).set a.val true) := by
  apply List.ext_getElem
  · simp [directedColumns_length]
  · intro i hi hj
    have hiN : i < N := by simpa [directedColumns_length] using hi
    by_cases he : i = b.val
    · have hb : (⟨i, hiN⟩ : Fin N) = b := Fin.ext he
      simp [directedColumns, he, columnBits_insert]
    · have hb : (⟨i, hiN⟩ : Fin N) ≠ b := by intro h; exact he (congrArg Fin.val h)
      simp [directedColumns, Ne.symm he, hb, columnBits_insert]

def knowledgeTrueCode : Code 18 := .seq (.op (.clear 15)) (.op (.pair 15 15 15))

theorem knowledgeTrueCode_exec (s : Store 18) :
    ∃ out, Exec knowledgeTrueCode s out 3 ∧ out 15 = Data.bit true := by
  let mid := (Op.clear (15 : Fin 18)).apply s
  let out := (Op.pair (15 : Fin 18) 15 15).apply mid
  exact ⟨out, Exec.seq (Exec.op (.clear 15) s) (Exec.op (.pair 15 15 15) mid), by rfl⟩

/-- Put updated column9 into the original matrix8 at column14. -/
def knowledgeWritebackCode : Code 18 := .seq (.op (.copy 15 9))
  (.seq (.op (.copy 9 8)) (.seq (adjacentWrite 14 15) (.op (.copy 8 9))))

theorem knowledgeWritebackCode_exec (columns : List Data) (col : Data) (k : ℕ)
    (s : Store 18) (hk : k < columns.length) (h8 : s 8 = Data.list columns)
    (h9 : s 9 = col) (h14 : s 14 = Data.unary k) :
    ∃ out, Exec knowledgeWritebackCode s out (14 * k + 19) ∧
      out 8 = Data.list (columns.set k col) := by
  let a := (Op.copy (15 : Fin 18) 9).apply s
  let b := (Op.copy (9 : Fin 18) 8).apply a
  obtain ⟨mid, hm, hm9⟩ := adjacentWrite_exec 14 15 k columns col b (by decide) hk
    (by simpa [b, a, Op.apply] using h14) (by simpa [b, a, Op.apply] using h8)
    (by simpa [b, a, Op.apply] using h9)
  let out := (Op.copy (8 : Fin 18) 9).apply mid
  refine ⟨out, ?_, by simpa [out, Op.apply] using hm9⟩
  have hh := Exec.seq (Exec.op (.copy 15 9) s) (Exec.seq (Exec.op (.copy 9 8) a)
    (Exec.seq hm (Exec.op (.copy 8 9) mid)))
  convert hh using 1
  omega

/-- Q8, tail13, head14. Inserting one learned orientation updates Q8 in place
in the source store, with all actual list copying charged by writeCode. -/
def knowledgeInsertCode : Code 18 := .seq (adjacentLookup 14 8 9)
  (.seq knowledgeTrueCode (.seq (adjacentWrite 13 15) knowledgeWritebackCode))

theorem knowledgeInsertCode_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (u v : Fin N)
    (s : Store 18) (h8 : s 8 = columnsData (directedColumns Q))
    (h13 : s 13 = Data.unary u.val) (h14 : s 14 = Data.unary v.val) :
    ∃ out, Exec knowledgeInsertCode s out (14 * u.val + 18 * v.val + 47) ∧
      out 8 = columnsData (directedColumns (insert (u, v) Q)) := by
  obtain ⟨a, ha, ha9⟩ := adjacentLookup_exec 14 8 9 v.val
    ((directedColumns Q).map (fun col : List Bool => Data.list (col.map Data.bit))) s (by decide) h14 h8
  rw [directedColumns_lookup] at ha9
  obtain ⟨b, hb, hb15⟩ := knowledgeTrueCode_exec a
  have hb13 : b 13 = Data.unary u.val := (hb.frame 13 (by decide)).trans ((ha.frame 13 (by decide)).trans h13)
  have hb9 := (hb.frame 9 (by decide)).trans ha9
  obtain ⟨c, hc, hc9⟩ := adjacentWrite_exec 13 15 u.val ((columnBits Q v).map Data.bit)
    (Data.bit true) b (by decide) (by simp [columnBits_length]) hb13 hb9 hb15
  have hc8 := (hc.frame 8 (by decide)).trans ((hb.frame 8 (by decide)).trans ((ha.frame 8 (by decide)).trans h8))
  have hc14 := (hc.frame 14 (by decide)).trans ((hb.frame 14 (by decide)).trans ((ha.frame 14 (by decide)).trans h14))
  obtain ⟨out, ho, ho8⟩ := knowledgeWritebackCode_exec
    ((directedColumns Q).map (fun col : List Bool => Data.list (col.map Data.bit)))
    (Data.list (((columnBits Q v).map Data.bit).set u.val (Data.bit true))) v.val c
    (by simp [directedColumns_length]) hc8 hc9 hc14
  refine ⟨out, ?_, ?_⟩
  · have hh := Exec.seq ha (Exec.seq hb (Exec.seq hc ho))
    convert hh using 1
    omega
  · simpa only [columnsData, directedColumns_insert, List.map_set] using ho8

theorem knowledgeInsertCode_bound {N : ℕ} (u v : Fin N) :
    14 * u.val + 18 * v.val + 47 ≤ 32 * N + 47 := by omega


end GeneralizedSorting.Machine

namespace GeneralizedSorting.RAM
open Machine

def knowledgeInsertResult (N : ℕ) (h : HeapState 18) :=
  let w := wordWidth (compilationBound knowledgeInsertCode h (32 * N + 47))
  wordRun (compiledWordProgram knowledgeInsertCode w) (4 * (32 * N + 47)) (compiledWordInitial w h)

theorem knowledgeInsert_word_correct {N : ℕ} (Q : Finset (Fin N × Fin N)) (u v : Fin N)
    (s : Store 18) (h8 : s 8 = columnsData (directedColumns Q))
    (h13 : s 13 = Data.unary u.val) (h14 : s 14 = Data.unary v.val)
    (h : HeapState 18) (hr : StoreRep h s) (hH : h.heap.Bounded) :
    let result := knowledgeInsertResult N h
    result.pc.val = codeSize knowledgeInsertCode ∧
      ∃ out t, WordRep (encodeHeap out) result.state ∧ StoreRep out t ∧
        t 8 = columnsData (directedColumns (insert (u, v) Q)) ∧
        t 13 = Data.unary u.val ∧ t 14 = Data.unary v.val := by
  obtain ⟨t, he, ho⟩ := knowledgeInsertCode_exec Q u v s h8 h13 h14
  obtain ⟨hp, out, hw, hrt⟩ := compile_budget_word_run he h hr hH (32 * N + 47) (knowledgeInsertCode_bound u v)
  exact ⟨hp, out, t, hw, hrt, ho, (he.frame 13 (by decide)).trans h13, (he.frame 14 (by decide)).trans h14⟩

theorem knowledgeInsert_word_observe {N : ℕ} (Q : Finset (Fin N × Fin N)) (u v : Fin N)
    (s : Store 18) (h8 : s 8 = columnsData (directedColumns Q))
    (h13 : s 13 = Data.unary u.val) (h14 : s 14 = Data.unary v.val)
    (h : HeapState 18) (hr : StoreRep h s) (hH : h.heap.Bounded) :
    let result := knowledgeInsertResult N h
    result.state.readData (N * (2 * N + 1)) (result.state.regs 8) =
      columnsData (directedColumns (insert (u, v) Q)) := by
  obtain ⟨_, out, t, hw, hrt, ho, _, _⟩ := knowledgeInsert_word_correct Q u v s h8 h13 h14 h hr hH
  dsimp only
  rw [WordRep.readData _ _ hw, hw.1]
  have hb : (t 8).nodes ≤ N * (2 * N + 1) := by
    rw [ho]
    have hh := columnsData_nodes (directedColumns (insert (u, v) Q)) N (by
      intro col hcol
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hcol
      simp [columnBits_length])
    simpa only [directedColumns_length] using hh
  exact (storeRep_readData out t hrt 8 _ hb).trans ho


end GeneralizedSorting.RAM

