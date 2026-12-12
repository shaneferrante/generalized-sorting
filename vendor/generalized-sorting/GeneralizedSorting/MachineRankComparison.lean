import GeneralizedSorting.MachineRankAccess
import GeneralizedSorting.MachineCompare


namespace GeneralizedSorting.Machine

def rankLookup8Registers : Fin 3 → Fin 8 := Fin.castLE (by decide)
def rankCompare8Registers : Fin 4 → Fin 8 := Fin.castLE (by decide)
theorem rankLookup8Registers_injective : Function.Injective rankLookup8Registers := by decide
theorem rankCompare8Registers_injective : Function.Injective rankCompare8Registers := by decide

def rankLookup8Code (index : Fin 8) : Code 8 := .seq (.op (.copy 0 index))
  (.seq (.op (.copy 1 4)) (lookupCode.rename rankLookup8Registers))

theorem rankLookup8Code_exec {N : ℕ} (rank : Equiv.Perm (Fin N)) (v : Fin N)
    (index : Fin 8) (s : Store 8) (h4 : s 4 = Data.list (rankValues rank))
    (hi : s index = Data.unary v.val) :
    ∃ out, Exec (rankLookup8Code index) s out (4 * v.val + 7) ∧
      out 2 = Data.unary (rank v).val := by
  let a := (Op.copy (0 : Fin 8) index).apply s
  let b := (Op.copy (1 : Fin 8) 4).apply a
  obtain ⟨small, he, ho, _, _⟩ := lookupCode_exec v.val (rankValues rank) (b ∘ rankLookup8Registers)
    (by simp [b, a, Op.apply, rankLookup8Registers, hi])
    (by simp [b, a, Op.apply, rankLookup8Registers, h4])
  obtain ⟨out, hr, hp⟩ := he.rename rankLookup8Registers rankLookup8Registers_injective b rfl
  refine ⟨out, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 0 index) s) (Exec.seq (Exec.op (.copy 1 4) a) hr)
    convert hh using 1
    omega
  · simpa only [rankValues_lookup] using (congrFun hp 2).trans ho

/-- Rank table4, vertices5/6, Boolean result2. Inputs are sampled public state,
not the hidden sorting rank. Both accesses and comparison are actual code. -/
def rankBeforeCode : Code 8 := .seq (rankLookup8Code 5) (.seq (.op (.copy 7 2))
  (.seq (rankLookup8Code 6) (.seq (.op (.copy 0 7))
    (.seq (.op (.copy 1 2)) (compareCode.rename rankCompare8Registers)))))

theorem rankBeforeCode_exec {N : ℕ} (rank : Equiv.Perm (Fin N)) (u v : Fin N)
    (s : Store 8) (h4 : s 4 = Data.list (rankValues rank))
    (h5 : s 5 = Data.unary u.val) (h6 : s 6 = Data.unary v.val) :
    ∃ out c, Exec rankBeforeCode s out c ∧ c ≤ 13 * N + 28 ∧
      out 2 = Data.bit (decide (rank u < rank v)) := by
  obtain ⟨a, ha, ha2⟩ := rankLookup8Code_exec rank u 5 s h4 h5
  let b := (Op.copy (7 : Fin 8) 2).apply a
  have hb7 : b 7 = Data.unary (rank u).val := by simpa [b, Op.apply] using ha2
  obtain ⟨d, hd, hd2⟩ := rankLookup8Code_exec rank v 6 b
    (by simpa [b, Op.apply] using (ha.frame 4 (by decide)).trans h4)
    (by simpa [b, Op.apply] using (ha.frame 6 (by decide)).trans h6)
  have hd7 : d 7 = Data.unary (rank u).val := (hd.frame 7 (by decide)).trans hb7
  let e := (Op.copy (0 : Fin 8) 7).apply d
  let f := (Op.copy (1 : Fin 8) 2).apply e
  obtain ⟨small, cc, hc, hcc, hc2, _⟩ := compareCode_exec (rank u).val (rank v).val (f ∘ rankCompare8Registers)
    (by simp [f, e, Op.apply, rankCompare8Registers, hd7])
    (by simp [f, e, Op.apply, rankCompare8Registers, hd2])
  obtain ⟨out, hr, hp⟩ := hc.rename rankCompare8Registers rankCompare8Registers_injective f rfl
  refine ⟨out, 4 * u.val + 4 * v.val + cc + 22, ?_, ?_, (congrFun hp 2).trans hc2⟩
  · have hh := Exec.seq ha (Exec.seq (Exec.op (.copy 7 2) a) (Exec.seq hd
      (Exec.seq (Exec.op (.copy 0 7) d) (Exec.seq (Exec.op (.copy 1 2) e) hr))))
    convert hh using 1
    omega
  · have hu := u.isLt
    have hv := v.isLt
    have hrank := (rank u).isLt
    omega

end GeneralizedSorting.Machine
