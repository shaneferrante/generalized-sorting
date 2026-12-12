import GeneralizedSorting.ExtensionConnectivity

/-! Weighted paths of valid rank transpositions. This is a proof-side distance,
not an operation evaluated by the sampler. Adjacent connectivity supplies its
existence and a polynomial diameter without using a footrule identity.
-/

namespace GeneralizedSorting

theorem rank_swap_reverse {N : ℕ} (x y : Equiv.Perm (Fin N)) (lo hi : Fin N)
    (h : y = x.trans (Equiv.swap lo hi)) : x = y.trans (Equiv.swap lo hi) := by
  rw [h]
  apply Equiv.ext
  intro v
  simp

inductive TranspositionPath {N : ℕ} (Q : Finset (Fin N × Fin N)) :
    Extension Q → Extension Q → ℕ → Prop where
  | refl (x) : TranspositionPath Q x x 0
  | cons {x y z : Extension Q} {c : ℕ} (lo hi : Fin N) (hlt : lo < hi)
      (hxy : y.val = x.val.trans (Equiv.swap lo hi))
      (tail : TranspositionPath Q y z c) :
      TranspositionPath Q x z (hi.val - lo.val + c)

theorem TranspositionPath.single {N : ℕ} {Q : Finset (Fin N × Fin N)}
    {x y : Extension Q} (lo hi : Fin N) (hlt : lo < hi)
    (hxy : y.val = x.val.trans (Equiv.swap lo hi)) :
    TranspositionPath Q x y (hi.val - lo.val) := by
  simpa using TranspositionPath.cons lo hi hlt hxy (TranspositionPath.refl y)

theorem TranspositionPath.trans {N : ℕ} {Q : Finset (Fin N × Fin N)}
    {x y z : Extension Q} {a b : ℕ}
    (p : TranspositionPath Q x y a) (q : TranspositionPath Q y z b) :
    TranspositionPath Q x z (a + b) := by
  induction p with
  | refl x => simpa using q
  | cons lo hi hlt hxy tail ih =>
    simpa [Nat.add_assoc] using TranspositionPath.cons lo hi hlt hxy (ih q)

theorem TranspositionPath.symm {N : ℕ} {Q : Finset (Fin N × Fin N)}
    {x y : Extension Q} {c : ℕ} (p : TranspositionPath Q x y c) :
    TranspositionPath Q y x c := by
  induction p with
  | refl x => exact .refl x
  | @cons x y z c lo hi hlt hxy tail ih =>
    have back := TranspositionPath.single lo hi hlt (rank_swap_reverse x.val y.val lo hi hxy)
    simpa [Nat.add_comm] using ih.trans back

theorem TranspositionPath.zero_eq {N : ℕ} {Q : Finset (Fin N × Fin N)}
    {x y : Extension Q} (p : TranspositionPath Q x y 0) : x = y := by
  generalize hc : 0 = c at p
  cases p with
  | refl => rfl
  | cons lo hi hlt hxy tail => omega

theorem adjacentMove_transposition_path {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x : Extension Q) (k : Fin (N - 1)) :
    ∃ c ≤ 1, TranspositionPath Q x (adjacentMove Q k x) c := by
  by_cases hvalid : Compatible Q (adjacentRankSwap k x.val)
  · have hstep : (adjacentMove Q k x).val = adjacentRankSwap k x.val := by
      simp [adjacentMove, restrictedMove, hvalid]
    refine ⟨1, le_rfl, ?_⟩
    have p := TranspositionPath.single (x := x) (y := adjacentMove Q k x)
      ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (by change k.val < k.val + 1; omega) hstep
    simpa using p
  · have hstay : adjacentMove Q k x = x := by simp [adjacentMove, restrictedMove, hvalid]
    refine ⟨0, by omega, ?_⟩
    rw [hstay]
    exact TranspositionPath.refl x

theorem AdjacentPath.transposition_path {N : ℕ} {Q : Finset (Fin N × Fin N)}
    {x y : Extension Q} {t : ℕ} (p : AdjacentPath Q x y t) :
    ∃ c ≤ t, TranspositionPath Q x y c := by
  induction p with
  | refl x => exact ⟨0, le_rfl, .refl x⟩
  | @cons x y t k tail ih =>
    obtain ⟨a, ha, pa⟩ := adjacentMove_transposition_path Q x k
    obtain ⟨b, hb, pb⟩ := ih
    exact ⟨a + b, by omega, pa.trans pb⟩

theorem transposition_path_exists {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) : ∃ c, TranspositionPath Q x y c := by
  obtain ⟨c, _, hp⟩ := (extension_adjacent_path Q x y).transposition_path
  exact ⟨c, hp⟩

noncomputable def transpositionDistance {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) : ℕ := by
  classical
  exact Nat.find (transposition_path_exists Q x y)

theorem transpositionDistance_path {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) : TranspositionPath Q x y (transpositionDistance Q x y) := by
  classical
  exact Nat.find_spec (transposition_path_exists Q x y)

theorem transpositionDistance_le_path {N : ℕ} {Q : Finset (Fin N × Fin N)}
    {x y : Extension Q} {c : ℕ} (p : TranspositionPath Q x y c) :
    transpositionDistance Q x y ≤ c := by
  classical
  exact Nat.find_min' (transposition_path_exists Q x y) p

@[simp] theorem transpositionDistance_self {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x : Extension Q) : transpositionDistance Q x x = 0 :=
  Nat.eq_zero_of_le_zero (transpositionDistance_le_path (TranspositionPath.refl x))

theorem transpositionDistance_eq_zero_iff {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) : transpositionDistance Q x y = 0 ↔ x = y := by
  constructor
  · intro h
    exact (h ▸ transpositionDistance_path Q x y).zero_eq
  · rintro rfl
    exact transpositionDistance_self Q x

theorem transpositionDistance_pos {N : ℕ} (Q : Finset (Fin N × Fin N))
    {x y : Extension Q} (hne : x ≠ y) : 1 ≤ transpositionDistance Q x y := by
  have h := (transpositionDistance_eq_zero_iff Q x y).not.mpr hne
  omega

theorem transpositionDistance_triangle {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y z : Extension Q) :
    transpositionDistance Q x z ≤ transpositionDistance Q x y + transpositionDistance Q y z :=
  transpositionDistance_le_path ((transpositionDistance_path Q x y).trans
    (transpositionDistance_path Q y z))

theorem transpositionDistance_symm {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) : transpositionDistance Q x y = transpositionDistance Q y x := by
  exact le_antisymm (transpositionDistance_le_path (transpositionDistance_path Q y x).symm)
    (transpositionDistance_le_path (transpositionDistance_path Q x y).symm)

theorem transpositionDistance_le_square {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x y : Extension Q) : transpositionDistance Q x y ≤ N ^ 2 := by
  obtain ⟨t, ht, hp⟩ := extension_adjacent_diameter Q x y
  obtain ⟨c, hc, hcp⟩ := hp.transposition_path
  exact (transpositionDistance_le_path hcp).trans (hc.trans ht)

theorem transpositionDistance_le_swap {N : ℕ} {Q : Finset (Fin N × Fin N)}
    {x y : Extension Q} (lo hi : Fin N) (hlt : lo < hi)
    (hxy : y.val = x.val.trans (Equiv.swap lo hi)) :
    transpositionDistance Q x y ≤ hi.val - lo.val :=
  transpositionDistance_le_path (TranspositionPath.single lo hi hlt hxy)

theorem transpositionDistance_adjacent_le {N : ℕ} (Q : Finset (Fin N × Fin N))
    (x : Extension Q) (k : Fin (N - 1)) :
    transpositionDistance Q x (adjacentMove Q k x) ≤ 1 := by
  obtain ⟨c, hc, hp⟩ := adjacentMove_transposition_path Q x k
  exact (transpositionDistance_le_path hp).trans hc

end GeneralizedSorting
