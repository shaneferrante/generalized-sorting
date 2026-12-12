import GeneralizedSorting.AdjacentSwap
import Mathlib.Order.Fin.Basic
import Mathlib.Order.WellFounded

/-! Corrective adjacent swaps stay inside the public compatible-order space.
Disagreements are counted on ordered vertex pairs, each inversion exactly once.
-/

namespace GeneralizedSorting

open Finset

def orderDisagreements {N : ℕ} (rank target : Equiv.Perm (Fin N)) :
    Finset (Fin N × Fin N) :=
  univ.filter (fun e => rank e.1 < rank e.2 ∧ target e.2 < target e.1)

theorem adjacent_swap_compare {N : ℕ} (lo hi a b : Fin N)
    (hadj : hi.val = lo.val + 1) :
    Equiv.swap lo hi a < Equiv.swap lo hi b ↔
      (a < b ∧ ¬ (a = lo ∧ b = hi)) ∨ (a = hi ∧ b = lo) := by
  have hne : lo ≠ hi := by intro h; subst hi; omega
  by_cases ha0 : a = lo <;> by_cases ha1 : a = hi <;>
    by_cases hb0 : b = lo <;> by_cases hb1 : b = hi <;>
    simp_all [Equiv.swap_apply_def] <;> omega

theorem pair_rank_eq_iff {N : ℕ} (rank : Equiv.Perm (Fin N))
    (e : Fin N × Fin N) (a b : Fin N) :
    (rank e.1 = a ∧ rank e.2 = b) ↔ e = (rank.symm a, rank.symm b) := by
  constructor
  · rintro ⟨ha, hb⟩
    exact Prod.ext (rank.apply_eq_iff_eq_symm_apply.mp ha) (rank.apply_eq_iff_eq_symm_apply.mp hb)
  · rintro rfl
    simp

theorem orderDisagreements_adjacent_swap {N : ℕ} (rank target : Equiv.Perm (Fin N))
    (lo hi : Fin N) (hadj : hi.val = lo.val + 1)
    (hinv : target (rank.symm hi) < target (rank.symm lo)) :
    orderDisagreements (rank.trans (Equiv.swap lo hi)) target =
      (orderDisagreements rank target).erase (rank.symm lo, rank.symm hi) := by
  ext e
  simp only [orderDisagreements, mem_filter, mem_univ, true_and, Equiv.trans_apply,
    mem_erase, adjacent_swap_compare lo hi _ _ hadj, pair_rank_eq_iff]
  constructor
  · rintro ⟨(⟨hf, hne⟩ | heq), ht⟩
    · exact ⟨hne, hf, ht⟩
    · subst e
      exact False.elim ((not_lt_of_ge hinv.le) ht)
  · rintro ⟨hne, hf, ht⟩
    exact ⟨Or.inl ⟨hf, hne⟩, ht⟩

theorem corrective_adjacent_swap_valid {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) (k : Fin (N - 1))
    (hinv : y.val (x.val.symm ⟨k.val + 1, by omega⟩) <
      y.val (x.val.symm ⟨k.val, by omega⟩)) :
    (adjacentMove Q k x).val = adjacentRankSwap k x.val := by
  apply adjacentMove_val_of_allowed
  intro he
  exact (not_lt_of_ge hinv.le) (y.property _ he)

/-- A corrective legal adjacent step removes exactly one disagreement. -/
theorem corrective_adjacent_swap_decreases {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) (k : Fin (N - 1))
    (hinv : y.val (x.val.symm ⟨k.val + 1, by omega⟩) <
      y.val (x.val.symm ⟨k.val, by omega⟩)) :
    (orderDisagreements (adjacentMove Q k x).val y.val).card + 1 =
      (orderDisagreements x.val y.val).card := by
  rw [corrective_adjacent_swap_valid Q x y k hinv]
  change (orderDisagreements (x.val.trans (Equiv.swap _ _)) y.val).card + 1 = _
  rw [orderDisagreements_adjacent_swap _ _ _ _ rfl hinv]
  apply card_erase_add_one
  simp only [orderDisagreements, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
  exact ⟨by change k.val < k.val + 1; omega, hinv⟩

theorem exists_corrective_adjacent_swap {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) (hne : x ≠ y) :
    ∃ k : Fin (N - 1), y.val (x.val.symm ⟨k.val + 1, by omega⟩) <
      y.val (x.val.symm ⟨k.val, by omega⟩) := by
  cases N with
  | zero => exact False.elim (hne (Subsingleton.elim _ _))
  | succ n =>
    by_contra hno
    push_neg at hno
    let f := x.val.symm.trans y.val
    have hmono : Monotone f := Fin.monotone_iff_le_succ.mpr (fun k => hno k)
    have hstrict : StrictMono f := hmono.strictMono_of_injective f.injective
    have heq : ∀ i, f i = i := fun i => le_antisymm (hstrict.le_id i) (hstrict.id_le i)
    apply hne
    apply Subtype.ext
    apply Equiv.ext
    intro v
    have h := heq (x.val v)
    simpa [f] using h.symm

inductive AdjacentPath {N : ℕ} (Q : Finset (Fin N × Fin N)) :
    Extension Q → Extension Q → ℕ → Prop where
  | refl (x) : AdjacentPath Q x x 0
  | cons {x y : Extension Q} {t : ℕ} (k : Fin (N - 1))
      (tail : AdjacentPath Q (adjacentMove Q k x) y t) : AdjacentPath Q x y (t + 1)

@[simp] theorem orderDisagreements_self {N : ℕ} (rank : Equiv.Perm (Fin N)) :
    orderDisagreements rank rank = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  have h := (mem_filter.mp he).2
  exact (lt_asymm h.1) h.2

/-- All compatible orders are connected by a number of legal adjacent moves
equal to their inversion count. This gives a polynomial diameter bound. -/
theorem extension_adjacent_path {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) :
    AdjacentPath Q x y (orderDisagreements x.val y.val).card := by
  generalize hm : (orderDisagreements x.val y.val).card = m
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases heq : x = y
    · subst x
      simp only [orderDisagreements_self, card_empty] at hm
      subst m
      exact AdjacentPath.refl y
    · obtain ⟨k, hk⟩ := exists_corrective_adjacent_swap Q x y heq
      have hdec := corrective_adjacent_swap_decreases Q x y k hk
      have hlt : (orderDisagreements (adjacentMove Q k x).val y.val).card < m := by omega
      have hpath := ih _ hlt (adjacentMove Q k x) rfl
      have hcons := AdjacentPath.cons k hpath
      convert hcons using 1
      omega

theorem extension_adjacent_diameter {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) : ∃ t ≤ N ^ 2, AdjacentPath Q x y t := by
  refine ⟨_, ?_, extension_adjacent_path Q x y⟩
  calc
    (orderDisagreements x.val y.val).card ≤ Fintype.card (Fin N × Fin N) := card_le_univ _
    _ = N ^ 2 := by simp [pow_two]

end GeneralizedSorting
