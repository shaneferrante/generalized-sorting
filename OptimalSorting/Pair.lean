import OptimalSorting.SearchBudget

/-! Two passes on the same original split, with fresh transposed samples on the
actual first-pass remainder. Failure in either pass aborts the pair. -/
namespace OptimalSorting.Incidences.Array
open Finset Model SearchProgram Layout SampleCount

variable {n : ℕ} {G : Graph n} (a : Array G)

def remainder (R : Finset ℕ) (rev : Bool) (q : ℕ) (r : Report) :=
  R.filter fun j => a.code (!rev) j ∉ r.selected ∧
    a.code rev j ∉ layerQuota q (a.neighbors R rev (a.code (!rev) j)) r.labels

theorem remainder_subset (R : Finset ℕ) (rev : Bool) (q : ℕ) (r : Report) :
    a.remainder R rev q r ⊆ R := filter_subset ..

def pair (R P : Finset ℕ) (hr : R ⊆ a.allSlots) (q t K : ℕ) {k N : ℕ}
    (mt₁ mt₂ : ℕ → Tape k (Fin a.width)) (w₁ w₂ : Tape N P) : Program G (Option (Finset ℕ)) :=
  (a.masked R P hr false q t K mt₁ w₁).bind fun
    | none => .done none
    | some x =>
      let U := a.remainder R false q x
      let hU := (a.remainder_subset R false q x).trans hr
      (a.masked U P hU true q t K mt₂ w₂).bind fun
        | none => .done none
        | some y => .done (some (a.remainder U true q y))

theorem pair_subset (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) (R P : Finset ℕ) (hr : R ⊆ a.allSlots)
    (q t K : ℕ) {k N : ℕ} (mt₁ mt₂ : ℕ → Tape k (Fin a.width)) (w₁ w₂ : Tape N P)
    (Z : Finset ℕ) (hz : (run h tape (a.pair R P hr q t K mt₁ mt₂ w₁ w₂) i).value = some Z) : Z ⊆ R := by
  rw [pair,run_bind] at hz
  cases h₁ : (run h tape (a.masked R P hr false q t K mt₁ w₁) i).value with
  | none => simp [h₁,run] at hz
  | some x =>
    simp only [h₁,run_bind] at hz
    split at hz
    next => contradiction
    next y _ => cases hz; exact (a.remainder_subset _ true q y).trans (a.remainder_subset R false q x)

theorem report_loss_eq (R E : Finset ℕ) (hr : R ⊆ a.allSlots) (he : E ⊆ R) (rev : Bool)
    (q : ℕ) (r : Report) :
    (a.layout R hr rev q).reportLoss E (some r) = (E ∩ a.remainder R rev q r).card := by
  let c := fun j => a.code (!rev) j ∈ r.selected ∨
    a.code rev j ∈ layerQuota q (a.neighbors R rev (a.code (!rev) j)) r.labels
  let covered := E.filter c
  let typed := (univ : Finset E).filter fun j => c j.val
  have hi : typed.image Subtype.val = covered := by
    ext j; simp only [typed,covered,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨u,hu,rfl⟩; exact ⟨u.property,hu⟩
    · rintro ⟨hj,hc⟩; exact ⟨⟨j,hj⟩,hc,rfl⟩
  have hcard : typed.card = covered.card :=
    (card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg card hi)
  have hout : E ∩ a.remainder R rev q r = E \ covered := by
    ext j; have h := @he j
    simp only [mem_inter,remainder,mem_filter,covered,mem_sdiff,c]; tauto
  change E.card-typed.card = _
  rw [hout,hcard,card_sdiff_of_subset (filter_subset ..)]

/-- Reversing the hidden order and exchanging the two roles preserves every
physical mistake. Restriction of the pending set removes exactly the missing slots. -/
theorem allBad_restrict (h : Hidden G) (R U : Finset ℕ) (hr : R ⊆ a.allSlots)
    (hu : U ⊆ R) (r₁ r₂ : Bool) (q : ℕ) :
    a.allBad h U (hu.trans hr) r₂ q = U ∩ a.allBad h R hr r₁ q := by
  ext j
  simp only [allBad,a.eligible_at,mem_inter,and_true]
  by_cases hj : j ∈ U
  · simp [hj,hu hj,hr (hu hj)]
  · simp [hj]

/-- On a fixed mask tape, the negative-column error outside the first cover is the
loss analyzed in Equation (1). A failed pass charges zero committed errors. -/
theorem expected_negative_remainder (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (hP : P.Nonempty) (rev : Bool) (q t K N : ℕ) (hK : 0 < K) (hN : 0 < N)
    {k : ℕ} (mt : ℕ → Tape k (Fin a.width)) :
    let E := (a.layout R hr rev q).eligible h R P (negativeMask h (a.columnSlot R hr rev q) t mt)
    let μ := (N:ℝ)*(E.card/(P.card:ℝ))
    average (fun w : Tape N P =>
      match (run h tape (a.masked R P hr rev q t K mt w) i).value with
      | none => (0:ℝ)
      | some r => ((E ∩ a.remainder R rev q r).card:ℝ)) ≤
      28*(P.card/(N:ℝ))*K*(1+Real.log (4+μ/K)) := by
  apply le_trans _ (a.masked_loss h tape i R P hr hP rev q t K N hK hN mt)
  apply average_mono
  intro w
  dsimp only
  split
  next he => simp [he,Layout.reportLoss]
  next r he =>
    rw [he,a.report_loss_eq _ _ hr (a.eligible_subset h R P hr rev q _)]

end OptimalSorting.Incidences.Array
