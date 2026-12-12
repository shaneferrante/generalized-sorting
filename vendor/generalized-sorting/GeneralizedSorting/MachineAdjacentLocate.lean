import GeneralizedSorting.MachineRankAccess

namespace GeneralizedSorting.Machine

def adjacentInverseRegisters : Fin 8 → Fin 18 := Fin.castLE (by decide)
theorem adjacentInverseRegisters_injective : Function.Injective adjacentInverseRegisters := by decide

/-- Q8,rank9,k10,N11 are preserved; inverse12,k+1 at15,nil16. -/
def adjacentInverse : Code 18 := .seq (.op (.copy 0 9)) (.seq (.op (.copy 7 11))
  (.seq (rankTableCode.rename adjacentInverseRegisters) (.seq (.op (.copy 12 1))
    (.seq (.op (.clear 16)) (.op (.pair 15 16 10))))))

theorem adjacentInverse_exec {N : ℕ} (rank : Equiv.Perm (Fin N)) (k : ℕ) (s : Store 18)
    (h9 : s 9 = Data.list (rankValues rank)) (h10 : s 10 = Data.unary k) (h11 : s 11 = Data.unary N) :
    ∃ out c, Exec adjacentInverse s out c ∧ c ≤ 14 * N * N + 20 * N + 19 ∧
      out 12 = Data.list (rankValues rank.symm) ∧ out 15 = Data.unary (k + 1) ∧ out 16 = .nil := by
  let a := (Op.copy (0 : Fin 18) 9).apply s
  let b := (Op.copy (7 : Fin 18) 11).apply a
  obtain ⟨small, c, he, hc, ho⟩ := rankTableCode_inverse rank (b ∘ adjacentInverseRegisters)
    (by simpa [b, a, Op.apply, adjacentInverseRegisters] using h9)
    (by simpa [b, a, Op.apply, adjacentInverseRegisters] using h11)
  obtain ⟨mid, hm, hp⟩ := he.rename adjacentInverseRegisters adjacentInverseRegisters_injective b rfl
  have hm1 := (congrFun hp 1).trans ho
  have hm10 : mid 10 = Data.unary k := by
    simpa [b, a, Op.apply] using (hm.frame 10 (by decide)).trans h10
  let d := (Op.copy (12 : Fin 18) 1).apply mid
  let e := (Op.clear (16 : Fin 18)).apply d
  let out := (Op.pair (15 : Fin 18) 16 10).apply e
  refine ⟨out, c + 10, ?_, by omega, ?_, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 0 9) s) (Exec.seq (Exec.op (.copy 7 11) a)
      (Exec.seq hm (Exec.seq (Exec.op (.copy 12 1) mid)
        (Exec.seq (Exec.op (.clear 16) d) (Exec.op (.pair 15 16 10) e)))))
    convert hh using 1
    omega
  · simpa [out, e, d, Op.apply] using hm1
  · simp [out, e, d, Op.apply, hm10, Data.unary]
  · simp [out, e, Op.apply]

def adjacentLocate : Code 18 := .seq adjacentInverse
  (.seq (adjacentLookup 10 12 13) (adjacentLookup 15 12 14))

theorem adjacentLocate_exec {N : ℕ} (rank : Equiv.Perm (Fin N)) (k : Fin (N - 1)) (s : Store 18)
    (h9 : s 9 = Data.list (rankValues rank)) (h10 : s 10 = Data.unary k.val) (h11 : s 11 = Data.unary N) :
    ∃ out c, Exec adjacentLocate s out c ∧ c ≤ 14 * N * N + 28 * N + 43 ∧
      out 13 = Data.unary (rank.symm ⟨k.val, by omega⟩).val ∧
      out 14 = Data.unary (rank.symm ⟨k.val + 1, by omega⟩).val ∧
      out 15 = Data.unary (k.val + 1) ∧ out 16 = .nil := by
  let lo : Fin N := ⟨k.val, by omega⟩
  let hi : Fin N := ⟨k.val + 1, by omega⟩
  obtain ⟨a, ca, ha, hca, ha12, ha15, ha16⟩ := adjacentInverse_exec rank k.val s h9 h10 h11
  have ha10 := (ha.frame 10 (by decide)).trans h10
  obtain ⟨b, hb, hb13⟩ := adjacentLookup_exec 10 12 13 k.val (rankValues rank.symm) a (by decide) ha10 ha12
  have hb12 := (hb.frame 12 (by decide)).trans ha12
  have hb15 := (hb.frame 15 (by decide)).trans ha15
  obtain ⟨out, ho, ho14⟩ := adjacentLookup_exec 15 12 14 (k.val + 1) (rankValues rank.symm) b (by decide) hb15 hb12
  refine ⟨out, ca + 8 * k.val + 24, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hh := Exec.seq ha (Exec.seq hb ho)
    convert hh using 1
    omega
  · have hk := k.isLt
    omega
  · have hh := (ho.frame 13 (by decide)).trans hb13
    exact hh.trans (rankValues_lookup rank.symm lo)
  · exact ho14.trans (rankValues_lookup rank.symm hi)
  · exact (ho.frame 15 (by decide)).trans hb15
  · exact (ho.frame 16 (by decide)).trans ((hb.frame 16 (by decide)).trans ha16)

end GeneralizedSorting.Machine
