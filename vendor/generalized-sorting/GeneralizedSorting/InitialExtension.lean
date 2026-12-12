import GeneralizedSorting.LinearExtensions
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Construct a compatible order by repeatedly scanning for a remaining source.
Only public Q and the remaining vertex set are inputs to the computation.
A compatible rank is used solely to prove that the scan cannot fail.
-/

namespace GeneralizedSorting

def sourceCandidate {N : ℕ} (Q : Finset (Fin N × Fin N))
    (S : Finset (Fin N)) (v : Fin N) : Prop :=
  v ∈ S ∧ ∀ u ∈ S, (u, v) ∉ Q

instance {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N)) (v : Fin N) :
    Decidable (sourceCandidate Q S v) := inferInstanceAs (Decidable (v ∈ S ∧ ∀ u ∈ S, (u, v) ∉ Q))

def pickSource {N : ℕ} (Q : Finset (Fin N × Fin N)) (S : Finset (Fin N)) : Option (Fin N) :=
  (List.finRange N).find? (fun v => decide (sourceCandidate Q S v))

theorem pickSource_spec {N : ℕ} (Q : Finset (Fin N × Fin N))
    (S : Finset (Fin N)) {v : Fin N} (h : pickSource Q S = some v) : sourceCandidate Q S v := by
  have hp := List.find?_some h
  exact of_decide_eq_true hp

theorem pickSource_exists {N : ℕ} (Q : Finset (Fin N × Fin N))
    (rank : Equiv.Perm (Fin N)) (hr : Compatible Q rank)
    (S : Finset (Fin N)) (hS : S.Nonempty) : ∃ v, pickSource Q S = some v := by
  obtain ⟨v, hv, hmin⟩ := S.exists_min_image rank hS
  have hs : sourceCandidate Q S v := by
    refine ⟨hv, ?_⟩
    intro u hu huv
    exact (not_lt_of_ge (hmin u hu)) (hr (u, v) huv)
  cases hc : pickSource Q S with
  | some a => exact ⟨a, rfl⟩
  | none =>
    have hn := List.find?_eq_none.mp hc v (List.mem_finRange v)
    exact False.elim (hn (decide_eq_true hs))

def topoListFuel {N : ℕ} (Q : Finset (Fin N × Fin N)) : ℕ → Finset (Fin N) → List (Fin N)
  | 0, _ => []
  | fuel + 1, S => match pickSource Q S with
    | none => []
    | some v => v :: topoListFuel Q fuel (S.erase v)

theorem topoListFuel_spec {N : ℕ} (Q : Finset (Fin N × Fin N))
    (rank : Equiv.Perm (Fin N)) (hr : Compatible Q rank) (fuel : ℕ)
    (S : Finset (Fin N)) (hcard : S.card ≤ fuel) :
    (topoListFuel Q fuel S).Nodup ∧
    (∀ v, v ∈ topoListFuel Q fuel S ↔ v ∈ S) ∧
    (∀ u ∈ S, ∀ v ∈ S, (u, v) ∈ Q →
      (topoListFuel Q fuel S).idxOf u < (topoListFuel Q fuel S).idxOf v) := by
  induction fuel generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [topoListFuel, hS]
  | succ fuel ih =>
    cases hc : pickSource Q S with
    | none =>
      have hS : S = ∅ := by
        by_contra hne
        obtain ⟨v, hv⟩ := pickSource_exists Q rank hr S (Finset.nonempty_iff_ne_empty.mpr hne)
        rw [hc] at hv
        contradiction
      simp only [topoListFuel, hc]
      simp [hS]
    | some a =>
      obtain ⟨ha, hsource⟩ := pickSource_spec Q S hc
      have he : (S.erase a).card ≤ fuel := by
        rw [Finset.card_erase_of_mem ha]
        omega
      obtain ⟨hnd, hmem, horder⟩ := ih (S.erase a) he
      simp only [topoListFuel, hc]
      refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_, ?_⟩
      · rw [hmem]
        exact Finset.notMem_erase a S
      · intro v
        rw [List.mem_cons, hmem]
        simp only [Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, hv⟩)
          · exact ha
          · exact hv
        · intro hv
          by_cases hva : v = a
          · exact Or.inl hva
          · exact Or.inr ⟨hva, hv⟩
      · intro u hu v hv huv
        have hva : v ≠ a := by
          intro h
          subst v
          exact hsource u hu huv
        by_cases hua : u = a
        · subst u
          simp [List.idxOf_cons_ne _ (Ne.symm hva)]
        · have ho := horder u (Finset.mem_erase.mpr ⟨hua, hu⟩)
            v (Finset.mem_erase.mpr ⟨hva, hv⟩) huv
          simpa only [List.idxOf_cons_ne _ (Ne.symm hua), List.idxOf_cons_ne _ (Ne.symm hva),
            Nat.succ_lt_succ_iff] using ho

def topoList {N : ℕ} (Q : Finset (Fin N × Fin N)) : List (Fin N) :=
  topoListFuel Q N Finset.univ

theorem topoList_nodup {N : ℕ} (Q : Finset (Fin N × Fin N))
    (h : Nonempty (Extension Q)) : (topoList Q).Nodup := by
  obtain ⟨rank, hr⟩ := h
  exact (topoListFuel_spec Q rank hr N Finset.univ (by simp)).1

theorem topoList_mem {N : ℕ} (Q : Finset (Fin N × Fin N))
    (h : Nonempty (Extension Q)) (v : Fin N) : v ∈ topoList Q := by
  obtain ⟨rank, hr⟩ := h
  exact (topoListFuel_spec Q rank hr N Finset.univ (by simp)).2.1 v |>.mpr (Finset.mem_univ v)

theorem topoList_order {N : ℕ} (Q : Finset (Fin N × Fin N))
    (h : Nonempty (Extension Q)) {u v : Fin N} (huv : (u, v) ∈ Q) :
    (topoList Q).idxOf u < (topoList Q).idxOf v := by
  obtain ⟨rank, hr⟩ := h
  exact (topoListFuel_spec Q rank hr N Finset.univ (by simp)).2.2
    u (Finset.mem_univ u) v (Finset.mem_univ v) huv

theorem topoList_length {N : ℕ} (Q : Finset (Fin N × Fin N))
    (h : Nonempty (Extension Q)) : (topoList Q).length = N := by
  have heq : (topoList Q).toFinset = Finset.univ := by
    ext v
    simp [topoList_mem Q h v]
  rw [← List.toFinset_card_of_nodup (topoList_nodup Q h), heq]
  simp

/-- The nonempty proof is erased: no compatible rank is supplied to execution. -/
def initialRank {N : ℕ} (Q : Finset (Fin N × Fin N)) (h : Nonempty (Extension Q)) :
    Equiv.Perm (Fin N) :=
  ((topoList_nodup Q h).getEquivOfForallMemList (topoList Q) (topoList_mem Q h)).symm.trans
    (finCongr (topoList_length Q h))

theorem initialRank_val {N : ℕ} (Q : Finset (Fin N × Fin N))
    (h : Nonempty (Extension Q)) (v : Fin N) :
    (initialRank Q h v).val = (topoList Q).idxOf v := rfl

def initialExtension {N : ℕ} (Q : Finset (Fin N × Fin N)) (h : Nonempty (Extension Q)) :
    Extension Q := ⟨initialRank Q h, by
      intro e he
      change (initialRank Q h e.1).val < (initialRank Q h e.2).val
      rw [initialRank_val, initialRank_val]
      exact topoList_order Q h he⟩

end GeneralizedSorting
