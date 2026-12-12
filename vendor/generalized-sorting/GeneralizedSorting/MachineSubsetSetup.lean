import GeneralizedSorting.MachineMaskSelect
import GeneralizedSorting.MachineTestEndpoints

namespace GeneralizedSorting.Machine

def subsetMaskData {m : ℕ} (S : Finset (Fin m)) : Data :=
  Data.list (List.ofFn (fun i => Data.bit (decide (i ∈ S))))

def subsetFilterRegisters : Fin 8 → Fin 60 := Fin.castLE (by decide)
theorem subsetFilterRegisters_injective : Function.Injective subsetFilterRegisters := by decide

/-- Filter public table58 with membership mask59; compute cardinality19,
selected table51 and fallback0 in22. No input table is manufactured for free. -/
def subsetSetupCode : Code 60 := .seq (.op (.copy 0 58)) (.seq (.op (.copy 1 59))
  (.seq (maskSelectCode.rename subsetFilterRegisters)
    (.seq (.op (.copy 51 2)) (.seq (.op (.copy 19 5)) (.op (.clear 22))))))

theorem subsetSetupCode_exec {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G)
    (S : Finset (Fin m)) (s : Store 60) (h58 : s 58 = queryTableData edgeAt)
    (h59 : s 59 = subsetMaskData S) :
    ∃ out cost, Exec subsetSetupCode s out cost ∧ cost ≤ 19 * m + 23 ∧
      out 19 = Data.unary S.card ∧ out 22 = .nil ∧
      out 51 = queryTableData (fun i => edgeAt (subsetIndex S i)) := by
  let a := (Op.copy (0 : Fin 60) 58).apply s
  let b := (Op.copy (1 : Fin 60) 59).apply a
  obtain ⟨small, cf, hf, hcf, ho2, ho5⟩ := maskSelect_subset_exec S (queryData ∘ edgeAt)
    (b ∘ subsetFilterRegisters)
    (by simpa [b, a, Op.apply, subsetFilterRegisters, queryTableData] using h58)
    (by simpa [b, a, Op.apply, subsetFilterRegisters, subsetMaskData] using h59)
  obtain ⟨mid, hm, hp⟩ := hf.rename subsetFilterRegisters subsetFilterRegisters_injective b rfl
  have hm2 : mid 2 = Data.list (List.ofFn (fun i => queryData (edgeAt (subsetIndex S i)))) :=
    (congrFun hp 2).trans ho2
  have hm5 : mid 5 = Data.unary S.card := (congrFun hp 5).trans ho5
  let c := (Op.copy (51 : Fin 60) 2).apply mid
  let d := (Op.copy (19 : Fin 60) 5).apply c
  let out := (Op.clear (22 : Fin 60)).apply d
  refine ⟨out, cf + 10, ?_, by omega, ?_, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 0 58) s) (Exec.seq (Exec.op (.copy 1 59) a)
      (Exec.seq hm (Exec.seq (Exec.op (.copy 51 2) mid) (Exec.seq (Exec.op (.copy 19 5) c) (Exec.op (.clear 22) d)))))
    convert hh using 1
    omega
  · simpa [out, d, c, Op.apply] using hm5
  · simp [out, Op.apply]
  · simpa [out, d, c, Op.apply, queryTableData, Function.comp_def] using hm2

end GeneralizedSorting.Machine
