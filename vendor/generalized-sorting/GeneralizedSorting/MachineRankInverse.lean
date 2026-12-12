import GeneralizedSorting.MachineRankTable

namespace GeneralizedSorting.Machine

def rankValues {N : ℕ} (rank : Equiv.Perm (Fin N)) : List Data :=
  (List.finRange N).map (fun v => Data.unary (rank v).val)

theorem idxOf_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).idxOf (f a) = xs.idxOf a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = a
    · subst x
      simp
    · have hfa : f x ≠ f a := fun hh => h (hf hh)
      simp [List.idxOf_cons_ne _ h, List.idxOf_cons_ne _ hfa, ih]

theorem fillRanks_permutation {N : ℕ} (rank : Equiv.Perm (Fin N)) :
    fillRanks ((List.finRange N).map rank) 0 (List.replicate N Data.nil) = rankValues rank.symm := by
  apply List.ext_getElem
  · simp [fillRanks_length, rankValues]
  · intro i hi hj
    have hiN : i < N := by simpa [fillRanks_length] using hi
    let v : Fin N := ⟨i, hiN⟩
    have hnd : ((List.finRange N).map rank).Nodup := (List.nodup_finRange N).map rank.injective
    have hmem : v ∈ (List.finRange N).map rank := by
      exact List.mem_map.mpr ⟨rank.symm v, List.mem_finRange _, rank.apply_symm_apply v⟩
    have hh := fillRanks_position ((List.finRange N).map rank) 0 (List.replicate N Data.nil)
      (by simp) hnd v hmem
    have hidx : ((List.finRange N).map rank).idxOf v = (rank.symm v).val := by
      simpa using idxOf_map_injective rank rank.injective (List.finRange N) (rank.symm v)
    rw [hidx] at hh
    simpa [List.getElem?_eq_getElem hi, rankValues, v] using hh

theorem rankTableCode_inverse {N : ℕ} (rank : Equiv.Perm (Fin N)) (s : Store 8)
    (h0 : s 0 = Data.list (rankValues rank)) (h7 : s 7 = Data.unary N) :
    ∃ out c, Exec rankTableCode s out c ∧ c ≤ 14 * N * N + 20 * N + 9 ∧
      out 1 = Data.list (rankValues rank.symm) := by
  obtain ⟨out, c, he, hc, ho⟩ := rankTableCode_exec ((List.finRange N).map rank) s
    (by simpa [rankValues, List.map_map] using h0) h7
  refine ⟨out, c, he, ?_, ?_⟩
  · simp only [List.length_map, List.length_finRange] at hc
    nlinarith
  · simpa only [fillRanks_permutation] using ho

end GeneralizedSorting.Machine
