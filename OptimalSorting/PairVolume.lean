import OptimalSorting.ScreenedRisk

namespace OptimalSorting.Incidences.Array
open Finset SampleCount Model SearchProgram Layout Independent
variable {n : ℕ} {G : Graph n} (a : Array G)

theorem layerQuota_bound (q : ℕ) (rows : Finset ℕ) (xs : List (Finset ℕ)) :
    (layerQuota q rows xs).card ≤ q := by
  induction xs generalizing rows with
  | nil => exact (Search.takeIds_card q rows).trans_le (min_le_left ..)
  | cons A xs ih =>
    let late := layerQuota q (rows \ A) xs
    have hc : late.card ≤ q := ih _
    change (late ∪ Search.takeIds (q-late.card) (rows ∩ A)).card ≤ q
    apply (card_union_le ..).trans
    rw [Search.takeIds_card]
    omega

def quotaSlots (R : Finset ℕ) (rev : Bool) (q : ℕ) (r : Report) :=
  R.filter fun j => a.code rev j ∈ layerQuota q (a.neighbors R rev (a.code (!rev) j)) r.labels

theorem quota_volume (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool) (q : ℕ) (r : Report) :
    (a.quotaSlots R rev q r).card ≤ (a.columns R rev).card*q := by
  let Q := a.quotaSlots R rev q r
  let c := a.code (!rev)
  have hcols : ∀ j ∈ Q, c j ∈ a.columns R rev := fun j hj => mem_image_of_mem _ (mem_filter.mp hj).1
  rw [card_eq_sum_card_fiberwise (s := Q) (t := a.columns R rev) (f := c) hcols]
  apply (sum_le_sum (g := fun _ => q) ?_).trans_eq (by simp)
  intro y _
  let F := Q.filter (c · = y)
  have him : F.image (a.code rev) ⊆ layerQuota q (a.neighbors R rev y) r.labels := by
    intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    obtain ⟨hj,hc⟩ := mem_filter.mp hj
    exact hc ▸ (mem_filter.mp hj).2
  have he : (F.image (a.code rev)).card = F.card := by
    apply card_image_of_injOn
    intro j hj l hl hh
    obtain ⟨hj,hc⟩ := mem_filter.mp hj
    obtain ⟨hl,hd⟩ := mem_filter.mp hl
    exact a.cell_inj (hr (mem_filter.mp hj).1) (hr (mem_filter.mp hl).1) rev hh (hc.trans hd.symm)
  exact he ▸ (card_le_card him).trans (layerQuota_bound ..)

theorem pass_volume (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ) (hr : R ⊆ a.allSlots)
    (rev : Bool) (q s K : ℕ) {k N : ℕ} {C : Finset ℕ} (hw : 0 < a.width) (d : Tape k (Fin a.width))
    (v : PassDraw C P a.width k N) (r : Report) (hv : (a.passReport h bits i R P hr rev q s K d v).value = some r) :
    (R \ a.remainder R rev q r).card ≤ K*a.width + (a.columns R rev).card*q := by
  let mt := extend C v.1 d
  let p := a.layout R hr rev q
  let neg := negativeMask h (a.columnSlot R hr rev q) s mt
  let I := observed P v.2 ∩ p.eligible h R P neg
  have hrep := (a.masked_run h bits i R P hr rev q s K mt v.2).1
  change (run h bits (a.masked R P hr rev q s K mt v.2) i).value = some r at hv
  rw [hrep,p.search_value] at hv
  have hk : r.selected.card ≤ K := by
    split at hv
    next hc => cases hv; exact hc
    next => contradiction
  let S := R.filter fun j => a.code (!rev) j ∈ r.selected
  have sub : R \ a.remainder R rev q r ⊆ S ∪ a.quotaSlots R rev q r := by
    intro j hj
    obtain ⟨hj,hno⟩ := mem_sdiff.mp hj
    by_cases hs : a.code (!rev) j ∈ r.selected
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,hs⟩)
    · have hq := fun (hn : a.code rev j ∉ layerQuota q (a.neighbors R rev (a.code (!rev) j)) r.labels) =>
        hno (mem_filter.mpr ⟨hj,hs,hn⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hj,not_not.mp hq⟩)
  have hstar := (a.star_union_le R hr (!rev) r.selected hw).trans (Nat.mul_le_mul_right a.width hk)
  exact ((card_le_card sub).trans (card_union_le ..)).trans (Nat.add_le_add hstar (a.quota_volume R hr rev q r))

theorem pair_volume (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (q s K : ℕ) {k N : ℕ} {C B : Finset ℕ} (hw : 0 < a.width)
    (d : Tape k (Fin a.width)) (v : PairDraw C B P a.width k N) {V : Finset ℕ}
    (hv : (run h bits (a.sampledPair R P hr q s K d v) i).value = some V) :
    (R \ V).card ≤ 2*(K*a.width) + ((a.columns R false).card+(a.columns R true).card)*q := by
  obtain ⟨v,w⟩ := v
  rw [a.sampledPair_value] at hv
  let r := a.passReport h bits i R P hr false q s K d v
  change (match r.value with | none => none | some _ => _) = some V at hv
  cases h₁ : r.value with
  | none => simp [h₁] at hv
  | some x =>
    let U := a.remainder R false q x
    have hu := a.remainder_subset R false q x
    let r' := a.passReport h bits (i+r.bits) U P (hu.trans hr) true q s K d w
    rw [h₁] at hv
    change r'.value.map (a.remainder U true q) = some V at hv
    cases h₂ : r'.value with
    | none => simp [h₂] at hv
    | some y =>
      simp only [h₂,Option.map_some,Option.some.injEq] at hv
      subst V
      have hh₁ := a.pass_volume h bits i R P hr false q s K hw d v x h₁
      have hh₂ := a.pass_volume h bits (i+r.bits) U P (hu.trans hr) true q s K hw d w y h₂
      have hU' : U ⊆ R := hu
      have hv' := a.remainder_subset U true q y
      rw [card_sdiff_of_subset hu] at hh₁
      rw [card_sdiff_of_subset hv'] at hh₂
      rw [card_sdiff_of_subset (hv'.trans hu)]
      have hcard := card_le_card hu
      have hco := Nat.mul_le_mul_right q (card_le_card (image_subset_image (f := a.code (!true)) hU'))
      change (a.columns U true).card*q ≤ (a.columns R true).card*q at hco
      change R.card-U.card ≤ _ at hh₁
      rw [Nat.add_mul]; omega

end OptimalSorting.Incidences.Array
