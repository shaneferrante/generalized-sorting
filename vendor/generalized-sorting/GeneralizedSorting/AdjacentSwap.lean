import GeneralizedSorting.LinearExtensions
import Mathlib.Tactic

/-! Exact validity criterion for swapping adjacent ranks. A rejection depends
only on a known arc between the two adjacent vertices; no reachability oracle
or hidden order is assumed by this criterion.
-/

namespace GeneralizedSorting

theorem adjacent_swap_lt_iff {N : ℕ} (lo hi a b : Fin N)
    (hadj : hi.val = lo.val + 1) (hab : a < b) :
    Equiv.swap lo hi a < Equiv.swap lo hi b ↔ ¬ (a = lo ∧ b = hi) := by
  have hne : lo ≠ hi := by intro h; subst hi; omega
  by_cases ha0 : a = lo <;> by_cases ha1 : a = hi <;>
    by_cases hb0 : b = lo <;> by_cases hb1 : b = hi <;>
    simp_all [Equiv.swap_apply_def] <;> omega

theorem compatible_adjacent_swap_iff {N : ℕ} (Q : Finset (Fin N × Fin N))
    (rank : Equiv.Perm (Fin N)) (hrank : Compatible Q rank) (k : Fin (N - 1)) :
    Compatible Q (adjacentRankSwap k rank) ↔
      (rank.symm ⟨k.val, by omega⟩, rank.symm ⟨k.val + 1, by omega⟩) ∉ Q := by
  let lo : Fin N := ⟨k.val, by omega⟩
  let hi : Fin N := ⟨k.val + 1, by omega⟩
  have hswap : ∀ e ∈ Q,
      (adjacentRankSwap k rank) e.1 < (adjacentRankSwap k rank) e.2 ↔
        ¬ (rank e.1 = lo ∧ rank e.2 = hi) := by
    intro e he
    exact adjacent_swap_lt_iff lo hi _ _ rfl (hrank e he)
  constructor
  · intro hnew hedge
    have hbad := (hswap _ hedge).mp (hnew _ hedge)
    exact hbad ⟨rank.apply_symm_apply lo, rank.apply_symm_apply hi⟩
  · intro hnot e he
    apply (hswap e he).mpr
    rintro ⟨hlo, hhi⟩
    have htail : e.1 = rank.symm lo := rank.apply_eq_iff_eq_symm_apply.mp hlo
    have hhead : e.2 = rank.symm hi := rank.apply_eq_iff_eq_symm_apply.mp hhi
    apply hnot
    change (rank.symm lo, rank.symm hi) ∈ Q
    rw [← htail, ← hhead]
    exact he

/-- A successful adjacent move really exchanges the two specified ranks. -/
theorem adjacentMove_val_of_allowed {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x : Extension Q) (k : Fin (N - 1))
    (h : (x.val.symm ⟨k.val, by omega⟩, x.val.symm ⟨k.val + 1, by omega⟩) ∉ Q) :
    (adjacentMove Q k x).val = adjacentRankSwap k x.val := by
  have hvalid := (compatible_adjacent_swap_iff Q x.val x.property k).mpr h
  simp [adjacentMove, restrictedMove, hvalid]

theorem adjacentMove_eq_of_forbidden {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x : Extension Q) (k : Fin (N - 1))
    (h : (x.val.symm ⟨k.val, by omega⟩, x.val.symm ⟨k.val + 1, by omega⟩) ∈ Q) :
    adjacentMove Q k x = x := by
  have hbad : ¬ Compatible Q (adjacentRankSwap k x.val) := by
    rw [compatible_adjacent_swap_iff Q x.val x.property k]
    exact not_not.mpr h
  simp [adjacentMove, restrictedMove, hbad]

/-- If swapping distant endpoints is valid, neither endpoint can have a known
forward arc to an intermediate vertex in the direction reversed by that swap.
This is the key validity fact for the inward moves in the coupling argument. -/
theorem long_swap_forbids_interior_arcs {N : ℕ} (Q : Finset (Fin N × Fin N))
    (rank : Equiv.Perm (Fin N)) (lo mid hi : Fin N)
    (hleft : lo < mid) (hright : mid < hi)
    (hswap : Compatible Q (rank.trans (Equiv.swap lo hi))) :
    (rank.symm lo, rank.symm mid) ∉ Q ∧ (rank.symm mid, rank.symm hi) ∉ Q := by
  have hml : mid ≠ lo := ne_of_gt hleft
  have hmh : mid ≠ hi := ne_of_lt hright
  constructor
  · intro he
    have h := hswap _ he
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hml hmh] at h
    exact (not_lt_of_ge hright.le) h
  · intro he
    have h := hswap _ he
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hml hmh] at h
    exact (not_lt_of_ge hleft.le) h

end GeneralizedSorting
