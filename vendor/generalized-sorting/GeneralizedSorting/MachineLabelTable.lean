import GeneralizedSorting.MachineRankAccess
import GeneralizedSorting.BoundedLabels

namespace GeneralizedSorting.Machine
open scoped BigOperators

def boundaryTable (N : ℕ) : List Data :=
  (List.range (N - 1)).flatMap (fun k => List.replicate (boundaryWeight N k) (Data.unary k))

def boundaryPrefix {N : ℕ} (k : Fin (N - 1)) : ℕ :=
  ∑ i : Fin k.val, boundaryWeight N i.val

theorem replicate_flatMap_lookup {α β : Type*} (xs : List α) (weight : α → ℕ) (value : α → β)
    (i : ℕ) (hi : i < xs.length) (j : ℕ) (hj : j < weight xs[i]) :
    (xs.flatMap (fun a => List.replicate (weight a) (value a)))[((xs.take i).map weight).sum + j]? = some (value xs[i]) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.getElem_cons_zero] at *
      rw [List.flatMap_cons, List.getElem?_append_left (by simpa using hj)]
      exact List.getElem?_replicate_of_lt hj
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have hh := ih i hi' hj
      simp only [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by simp; omega)]
      simpa only [List.length_replicate, Nat.add_assoc, Nat.add_sub_cancel_left] using hh

theorem boundaryTable_finRange (N : ℕ) : boundaryTable N =
    (List.finRange (N - 1)).flatMap (fun k => List.replicate (boundaryWeight N k.val) (Data.unary k.val)) := by
  rw [boundaryTable, ← List.map_coe_finRange (N - 1), List.flatMap_map]

theorem boundaryPrefix_take {N : ℕ} (k : Fin (N - 1)) :
    (((List.finRange (N - 1)).take k.val).map (fun v => boundaryWeight N v.val)).sum = boundaryPrefix k := by
  have hlist : ((List.finRange (N - 1)).take k.val).map (fun v => boundaryWeight N v.val) =
      List.ofFn (fun i : Fin k.val => boundaryWeight N i.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [hlist, List.sum_ofFn]
  rfl

theorem boundaryTable_lookup {N : ℕ} (k : Fin (N - 1))
    (j : Fin (boundaryWeight N k.val)) :
    (boundaryTable N)[boundaryPrefix k + j.val]?.getD .nil = Data.unary k.val := by
  have hh := replicate_flatMap_lookup (List.finRange (N - 1)) (fun v => boundaryWeight N v.val)
    (fun v => Data.unary v.val) k.val (by simp) j.val (by simp)
  rw [boundaryPrefix_take] at hh
  simpa only [boundaryTable_finRange, List.getElem_finRange, Option.getD_some] using congrArg (fun a => a.getD .nil) hh

theorem boundaryTable_length (N : ℕ) : (boundaryTable N).length = chainMass N := by
  rw [boundaryTable_finRange]
  simp only [List.length_flatMap, List.length_replicate]
  rw [← List.ofFn_eq_map]
  exact List.sum_ofFn

theorem extensionLabel_value {N : ℕ} (c : ExtensionChoice N) :
    (extensionLabelEquiv N c).val = 2 * (boundaryPrefix c.1.1 + c.1.2.val) + (if c.2 then 1 else 0) := by
  change (finTwoEquiv.symm c.2).val + 2 * (finSigmaFinEquiv c.1).val = _
  rw [finSigmaFinEquiv_apply]
  cases c.2 <;> simp [finTwoEquiv, boundaryPrefix, boundaryWeight, Nat.add_comm]

theorem extensionLabel_half {N : ℕ} (c : ExtensionChoice N) :
    (extensionLabelEquiv N c).val / 2 = boundaryPrefix c.1.1 + c.1.2.val := by
  rw [extensionLabel_value]
  cases c.2 with
  | false => simp
  | true => simp; omega

theorem extensionLabel_coin {N : ℕ} (c : ExtensionChoice N) :
    ((extensionLabelEquiv N c).val % 2 == 1) = c.2 := by
  rw [extensionLabel_value]
  cases c.2 <;> simp

theorem boundaryTable_decode {N : ℕ} (label : Fin (extensionLabelCount N)) :
    (boundaryTable N)[label.val / 2]?.getD .nil =
      Data.unary ((extensionLabelEquiv N).symm label).1.1.val ∧
    (label.val % 2 == 1) = ((extensionLabelEquiv N).symm label).2 := by
  let c := (extensionLabelEquiv N).symm label
  have he : extensionLabelEquiv N c = label := (extensionLabelEquiv N).apply_symm_apply label
  rw [← he]
  simp only [Equiv.symm_apply_apply]
  constructor
  · rw [extensionLabel_half]
    exact boundaryTable_lookup c.1.1 c.1.2
  · exact extensionLabel_coin c

end GeneralizedSorting.Machine
