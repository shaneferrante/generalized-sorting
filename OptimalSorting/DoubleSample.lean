import OptimalSorting.CrossCost
import OptimalSorting.CoarseVC

namespace OptimalSorting.Coarse
open Finset SampleCount CrossCost
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {m : ℕ}

theorem average_comm {β γ : Type*} [Fintype β] [Fintype γ] (f : β → γ → ℝ) :
    average (fun b => average (fun c => f b c)) = average (fun c => average (fun b => f b c)) := by
  unfold average
  simp_rw [← Finset.sum_div]
  rw [Finset.sum_comm]; ring

theorem average_equiv {β γ : Type*} [Fintype β] [Fintype γ] (e : β ≃ γ) (f : γ → ℝ) :
    average (fun b => f (e b)) = average f := by
  unfold average
  rw [e.sum_comp, Fintype.card_congr e]

theorem average_pair {β γ : Type*} [Fintype β] [Fintype γ] (f : β × γ → ℝ) :
    average f = average (fun b => average (fun c => f (b,c))) := by
  unfold average
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp_rw [← Finset.sum_div]; ring

abbrev Pair (m : ℕ) (α : Type*) := Tape m α × Tape m α

def entry (w : Pair m α) (i : Fin m) (b : Bool) := if b then w.2 i else w.1 i

def swap (c : Tape m Bool) : Pair m α ≃ Pair m α where
  toFun w := (fun i => entry w i (c i), fun i => entry w i (!(c i)))
  invFun w := (fun i => entry w i (c i), fun i => entry w i (!(c i)))
  left_inv w := by ext i <;> cases h : c i <;> simp [entry,h]
  right_inv w := by ext i <;> cases h : c i <;> simp [entry,h]

def trace (w : Pair m α) (R : Finset α) : Finset (Fin m × Bool) :=
  univ.filter fun ib => entry w ib.1 ib.2 ∈ R

def maskEvent (r : Finset (Fin m × Bool)) (k : ℕ) : Finset (Tape m Bool) :=
  univ.filter fun c => (∀ i, (i,c i) ∉ r) ∧ k ≤ (univ.filter fun i => (i,!(c i)) ∈ r).card

theorem mask_count (r : Finset (Fin m × Bool)) (k : ℕ) :
    (maskEvent r k).card ≤ 2^(m-k) := by
  let A := univ.filter fun i => (i,false) ∈ r ∨ (i,true) ∈ r
  let force := fun i : A => decide ((i.val,false) ∈ r)
  have hsize {c : Tape m Bool} (hc : c ∈ maskEvent r k) : k ≤ A.card := by
    apply (Finset.mem_filter.mp hc).2.2.trans (Finset.card_le_card _)
    intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    cases he : c i <;> simp_all [A]
  by_cases h : k ≤ A.card
  · have hsub : maskEvent r k ⊆ box A force univ := by
      intro c hc
      apply Fintype.mem_piFinset.mpr
      intro i
      split
      next hi =>
        have hh := (Finset.mem_filter.mp hc).2.1 i
        have hU := (Finset.mem_filter.mp hi).2
        cases he : c i <;> simp_all [force]
      next => simp
    apply (Finset.card_le_card hsub).trans
    rw [box_card]
    simp only [Finset.card_univ,Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left h _)
  · have hem : maskEvent r k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun _ hi => h (hsize hi))
    simp [hem]

def twoEvent (C : Finset (Finset α)) (k : ℕ) (w : Pair m α) : Prop :=
  ∃ R ∈ C, hits R w.1 = 0 ∧ k ≤ hits R w.2

instance (C : Finset (Finset α)) (k : ℕ) (w : Pair m α) : Decidable (twoEvent C k w) :=
  inferInstanceAs (Decidable (∃ R ∈ C, _))

omit [Fintype α] [Nonempty α] in
theorem swapped_count (C : Finset (Finset α)) (w : Pair m α) (k : ℕ) :
    (univ.filter fun c : Tape m Bool => twoEvent C k (swap c w)).card ≤
      (C.image (trace w)).card * 2^(m-k) := by
  let T := C.image (trace w)
  have hsub : (univ.filter fun c : Tape m Bool => twoEvent C k (swap c w)) ⊆
      T.biUnion (fun r => maskEvent r k) := by
    intro c hc
    obtain ⟨R,hR,h0,hk⟩ := (Finset.mem_filter.mp hc).2
    refine Finset.mem_biUnion.mpr ⟨trace w R, Finset.mem_image_of_mem _ hR,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · simpa [hits, Finset.filter_eq_empty_iff, trace, swap] using h0
    · simpa [hits, trace, swap] using hk
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ T, (maskEvent r k).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ T, 2^(m-k) := Finset.sum_le_sum fun r _ => mask_count r k
    _ = _ := by simp [T]

theorem indicator_average {β : Type*} [Fintype β] (p : β → Prop) [DecidablePred p] :
    average (fun b => if p b then (1:ℝ) else 0) =
      (univ.filter p).card / (Fintype.card β : ℝ) := by simp [average]

omit [Nonempty α] in
theorem two_sample_bound (C : Finset (Finset α)) (k T : ℕ) (hk : k ≤ m)
    (hT : ∀ w : Pair m α, (C.image (trace w)).card ≤ T) :
    average (fun w : Pair m α => if twoEvent C k w then 1 else 0) ≤ T/(2:ℝ)^k := by
  let f := fun w : Pair m α => if twoEvent C k w then (1:ℝ) else 0
  have h (w : Pair m α) :
      average (fun c : Tape m Bool => f (swap c w)) ≤ T/(2:ℝ)^k := by
    rw [indicator_average]
    simp only [Tape, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    have hc := (swapped_count C w k).trans (Nat.mul_le_mul_right _ (hT w))
    calc
      _ ≤ ((T:ℝ)*2^(m-k))/(2:ℝ)^m := by gcongr; exact_mod_cast hc
      _ = _ := by
        have he : (2:ℝ)^m = 2^k*2^(m-k) := by rw [← pow_add]; congr 1; omega
        rw [he]; field_simp
  have he (c : Tape m Bool) : average (fun w : Pair m α => f (swap c w)) = average f :=
    average_equiv (swap c) f
  have hh := average_le_const (fun w : Pair m α => average (fun c : Tape m Bool => f (swap c w)))
    (T/(2:ℝ)^k) (by positivity) h
  rwa [average_comm, show (fun c : Tape m Bool => average (fun w : Pair m α => f (swap c w))) =
      (fun _ => average f) from funext he, average_const] at hh

def badTraining (C : Finset (Finset α)) (ε : ℝ) (w : Tape m α) : Prop :=
  ∃ R ∈ C, ε ≤ mass R ∧ hits R w = 0

noncomputable instance (C : Finset (Finset α)) (ε : ℝ) (w : Tape m α) :
    Decidable (badTraining C ε w) := Classical.propDecidable _

/-- With mε ≥ 2k, a fresh ghost sample hits each large range at least k times
with probability ≥ ε/2. This first-moment version suffices for fixed ε. -/
theorem ghost_lower (ε : ℝ) (hm : 0 < m) (R : Finset α) (hR : ε ≤ mass R)
    (k : ℕ) (hk : 2*(k:ℝ) ≤ m*ε) :
    ε/2 ≤ average (fun w : Tape m α => if k ≤ hits R w then 1 else 0) := by
  let A := univ.filter fun w : Tape m α => k ≤ hits R w
  have h := uniform_split (fun w : Tape m α => (hits R w : ℝ)) m k
    (fun w => Nat.cast_le.mpr (by simpa [hits] using (univ.filter (fun i => w i ∈ R)).card_le_univ))
    (by positivity) A (fun w hw => Nat.cast_le.mpr (by simp [A] at hw; omega))
  rw [mean_hits] at h
  rw [indicator_average]
  have hM : (0:ℝ) < m := by positivity
  change ε/2 ≤ (A.card:ℝ) / Fintype.card (Tape m α)
  apply le_of_not_gt
  intro hlt
  nlinarith [mul_lt_mul_of_pos_left hlt hM, mul_le_mul_of_nonneg_left hR hM.le]

/-- A finite ε-net estimate for with-replacement samples. The trace bound can depend on
the sample length and the VC dimension. It is uniform over the observed sample values. -/
theorem epsilon_net (C : Finset (Finset α)) (ε : ℝ) (hε : 0 < ε) (hm : 0 < m)
    (k T : ℕ) (hk : k ≤ m) (hlarge : 2*(k:ℝ) ≤ m*ε)
    (hT : ∀ w : Pair m α, (C.image (trace w)).card ≤ T) :
    average (fun w : Tape m α => if badTraining C ε w then 1 else 0) ≤
      (2/ε) * (T / (2:ℝ)^k) := by
  classical
  let f := fun w : Tape m α => if badTraining C ε w then (1:ℝ) else 0
  have hpoint (w : Tape m α) :
      (ε/2)*f w ≤ average (fun w' : Tape m α => if twoEvent C k (w,w') then 1 else 0) := by
    by_cases h : badTraining C ε w
    · obtain ⟨R, hr, hsz, h0⟩ := h
      have hbad : badTraining C ε w := ⟨R,hr,hsz,h0⟩
      simp only [f, if_pos hbad, mul_one]
      apply (ghost_lower ε hm R hsz k hlarge).trans
      apply average_mono
      intro w'
      by_cases hh : k ≤ hits R w'
      · simp [hh, (show twoEvent C k (w,w') from ⟨R,hr,h0,hh⟩)]
      · simp [hh]; split <;> norm_num
    · simp only [f, if_neg h, mul_zero]
      unfold average; positivity
  have hh := average_mono _ _ hpoint
  rw [average_mul, ← average_pair (fun w : Pair m α => if twoEvent C k w then (1:ℝ) else 0)] at hh
  have h := hh.trans (two_sample_bound C k T hk hT)
  change average f ≤ _
  have hh' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/ε)
  calc
    _ = (2/ε)*(ε/2*average f) := by field_simp
    _ ≤ _ := hh'

end OptimalSorting.Coarse
