import OptimalSorting.CoarseProbability
import OptimalSorting.Model
import Mathlib.Data.List.NodupEquivFin

namespace OptimalSorting.Coarse
open Model Finset SampleCount CrossCost

theorem topSort_extension {n : ℕ} (A : Finset (Arc n)) (rank : Vertex n → ℕ)
    (ha : ∀ e ∈ A, rank e.1 < rank e.2) (k : ℕ) (R : Finset (Vertex n)) (hk : R.card = k) :
    let xs := topSort A R k
    xs.toFinset = R ∧ xs.Nodup ∧
      ∀ u ∈ R, ∀ v ∈ R, (u,v) ∈ A → xs.idxOf u < xs.idxOf v := by
  induction k generalizing R with
  | zero =>
    have he := Finset.card_eq_zero.mp hk
    simp [topSort,he]
  | succ k ih =>
    have hn : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image R rank hn
    have hs : (sources A R).Nonempty := ⟨z,Finset.mem_filter.mpr ⟨hz,fun u hu he =>
      (Nat.not_lt_of_ge (hmin _ hu)) (ha _ he)⟩⟩
    let v := (sources A R).min' hs
    obtain ⟨hv,hsrc⟩ := Finset.mem_filter.mp (show v ∈ sources A R from Finset.min'_mem _ _)
    obtain ⟨he,hd,ho⟩ := ih (R.erase v) (by rw [Finset.card_erase_of_mem hv,hk]; omega)
    let xs := topSort A (R.erase v) k
    change xs.toFinset = R.erase v at he
    have hnot : v ∉ xs := fun h => (Finset.notMem_erase v R) (he ▸ List.mem_toFinset.mpr h)
    simp only [topSort, dif_pos hs]
    change (v::xs).toFinset = R ∧ (v::xs).Nodup ∧ _
    refine ⟨by simp [he,Finset.insert_erase hv], List.nodup_cons.mpr ⟨hnot,hd⟩, ?_⟩
    intro u hu y hy hEdge
    have hyne : y ≠ v := fun h => hsrc u hu (h ▸ hEdge)
    change (v::xs).idxOf u < (v::xs).idxOf y
    by_cases hu' : u = v
    · subst u; simp [Ne.symm hyne]
    · have hbefore := ho u (Finset.mem_erase.mpr ⟨hu',hu⟩) y
        (Finset.mem_erase.mpr ⟨hyne,hy⟩) hEdge
      change xs.idxOf u < xs.idxOf y at hbefore
      simpa [List.idxOf_cons, Ne.symm hu', Ne.symm hyne, hu', hyne] using hbefore

def training {n m} {G : Graph n} {F : Finset (Edge G)} (w : Tape m F) :=
  List.ofFn fun j => (w j).val

def coarse {n m} (G : Graph n) (F : Finset (Edge G)) (w : Tape m F) : Program G (List (Vertex n)) :=
  queryList (training w) ∅ fun A => topSort A univ n

def truth {n} {G : Graph n} (h : Hidden G) (e : Edge G) := oriented e.val (h.answer e)

def disagreement {n} {G : Graph n} (h : Hidden G) (F : Finset (Edge G)) (xs : List (Vertex n)) :
    Finset F := univ.filter fun e => xs.idxOf (truth h e.val).2 < xs.idxOf (truth h e.val).1

theorem coarse_queries {n m} (G : Graph n) (F : Finset (Edge G)) (h : Hidden G)
    (w : Tape m F) (tape : ℕ → Bool) (i : ℕ) : (run h tape (coarse G F w) i).queries = m := by
  simp [coarse, run_queryList, training]

/-- The actual queried topological extension has a linear query budget and the
uniform-sample error probability of the manuscript's coarse prediction lemma. -/
theorem coarse_failure {n} (G : Graph (n+1)) (F : Finset (Edge G)) (hF : F.Nonempty)
    (h : Hidden G) (q : ℕ) (hq : 0 < q) (tape : ℕ → Bool) (i : ℕ) :
    average (fun w : Tape (sampleSize q (n+1)) F =>
      if (1/(q:ℝ)) ≤ mass (disagreement h F (run h tape (coarse G F w) i).value)
      then 1 else 0) ≤ (2*q:ℝ)/2^(n+1) := by
  classical
  haveI : Nonempty F := hF.to_subtype
  let u := fun e : F => (truth h e.val).2
  let v := fun e : F => (truth h e.val).1
  have hne (e : F) : u e ≠ v e := by
    have he := oriented_rank_lt h e.val
    change h.rank (v e) < h.rank (u e) at he
    intro eq; rw [eq] at he; omega
  apply (average_mono _ _ ?_).trans (consistent_sample_failure u v hne q hq)
  intro w
  let A := trueArcs h (training w)
  let xs := topSort A univ (n+1)
  have hout : (run h tape (coarse G F w) i).value = xs := by simp [coarse,run_queryList,xs,A]
  obtain ⟨hxs, hnd, hconsistent⟩ := topSort_extension A h.rank (trueArcs_valid h _) (n+1) univ (by simp)
  have hmem (z : Vertex (n+1)) : z ∈ xs := List.mem_toFinset.mp (hxs.symm ▸ Finset.mem_univ z)
  have hn : xs.length = n+1 := by rw [← List.toFinset_card_of_nodup hnd, hxs]; simp
  let rankPerm := (List.Nodup.getEquivOfForallMemList xs hnd hmem).symm.trans (finCongr hn)
  let err := disagreement h F xs
  have herr : err ∈ patterns u v := Finset.mem_image.mpr ⟨rankPerm,Finset.mem_univ _,rfl⟩
  have h0 : hits err w = 0 := by
    simp only [hits, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
    intro j hj
    have he : (v (w j),u (w j)) ∈ A := by
      apply List.mem_toFinset.mpr
      apply List.mem_map.mpr
      exact ⟨(w j).val, List.mem_ofFn.mpr ⟨j,rfl⟩, rfl⟩
    exact (hconsistent _ (mem_univ _) _ (mem_univ _) he).asymm (Finset.mem_filter.mp hj).2
  rw [hout]
  change (if 1/(q:ℝ) ≤ mass err then (1:ℝ) else 0) ≤
    if badTraining (patterns u v) (1/(q:ℝ)) w then 1 else 0
  by_cases hlarge : 1/(q:ℝ) ≤ mass err
  · have hbad : badTraining (patterns u v) (1/(q:ℝ)) w := ⟨err,herr,hlarge,h0⟩
    rw [if_pos hlarge, if_pos hbad]
  · rw [if_neg hlarge]; split <;> norm_num

end OptimalSorting.Coarse
