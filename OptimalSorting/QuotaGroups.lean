import OptimalSorting.SearchProgram

namespace OptimalSorting.QuotaGroups
open Finset SearchProgram.Layout

/-- Rows untouched by any layer come first. Earlier first-touch layers have
lower priority. Row identifiers break ties within each group. -/
def groups (U : Finset ℕ) : List (Finset ℕ) → List (List ℕ)
  | [] => [sortRows U]
  | a::as => groups (U \ a) as ++ [sortRows (U∩a)]

theorem members (U : Finset ℕ) (ls : List (Finset ℕ)) : (groups U ls).flatten.toFinset = U := by
  induction ls generalizing U with
  | nil => simp [groups,sortRows]
  | cons a ls ih =>
    simp only [groups,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.toFinset_append,ih,sortRows,sort_toFinset]
    ext y; simp only [mem_union,mem_sdiff,mem_inter]; tauto

theorem distinct (U : Finset ℕ) (ls : List (Finset ℕ)) : (groups U ls).flatten.Nodup := by
  induction ls generalizing U with
  | nil => simp [groups,sortRows]
  | cons a ls ih =>
    simp only [groups,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.nodup_append]
    refine ⟨ih _,Finset.sort_nodup ..,?_⟩
    intro x hx z hz eq
    subst z
    have h : x∈((groups (U \ a) ls).flatten).toFinset := List.mem_toFinset.mpr hx
    rw [members] at h
    exact (mem_sdiff.mp h).2 (mem_inter.mp ((mem_sort _).mp hz)).2

theorem take_groups (k : ℕ) (U : Finset ℕ) (ls : List (Finset ℕ)) :
    (((groups U ls).flatten).take k).toFinset = layerQuota k U ls := by
  induction ls generalizing U with
  | nil => simp [groups,sortRows,layerQuota,Search.takeIds]
  | cons a ls ih =>
    let xs := (groups (U \ a) ls).flatten
    have hcard : (layerQuota k (U \ a) ls).card = min k xs.length := by
      rw [← ih,List.toFinset_card_of_nodup ((distinct ..).take),List.length_take]
    simp only [groups,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.take_append,List.toFinset_append,ih,layerQuota]
    rw [hcard,show k-min k xs.length=k-xs.length by omega]
    rfl

theorem filter_sort (U : Finset ℕ) (f : ℕ → Bool) :
    (sortRows U).filter f = sortRows (U.filter (fun u => f u = true)) := by
  let xs := (sortRows U).filter f
  have he : xs.toFinset = U.filter (fun u => f u = true) := by ext u; simp [xs,sortRows]
  have hd : xs.Nodup := (Finset.sort_nodup (· ≤ ·) U).filter _
  exact ((List.toFinset_sort (· ≤ ·) hd).mpr ((Finset.sort_sorted (· ≤ ·) U).filter _)).symm.trans (congrArg sortRows he)

end OptimalSorting.QuotaGroups
