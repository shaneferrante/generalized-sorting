import OptimalSorting.PairErrors
import OptimalSorting.Independent

namespace OptimalSorting.Incidences.Array
open Finset Model SampleCount SearchProgram Layout Mask CrossCost Independent
variable {n : ℕ} {G : Graph n} (a : Array G)

/-- The flag of Section 5.1 compares the observed bad fraction to t/(128D). -/
def flagBit {D k : ℕ} (h : Hidden G) (s : Slots G (Fin D)) (t : ℕ) (w : Tape k (Fin D)) :=
  decide (t*k ≤ 128*D*hits (badSet h s) w)

def flagColumns {D k : ℕ} (slots : ℕ → Slots G (Fin D)) (t : ℕ) (w : ℕ → Tape k (Fin D)) :
    List ℕ → Finset ℕ → Program G (Finset ℕ)
  | [], F => .done F
  | y::ys, F => tally (slots y) (fun b => flagColumns slots t w ys
      (if t*k ≤ 128*D*b then insert y F else F)) (List.ofFn (w y)) 0

theorem flagColumns_run {D k : ℕ} (h : Hidden G) (bits : ℕ → Bool) (i : ℕ)
    (slots : ℕ → Slots G (Fin D)) (t : ℕ) (w : ℕ → Tape k (Fin D)) (ys : List ℕ) (F : Finset ℕ) :
    let r := run h bits (flagColumns slots t w ys F) i
    r.value = F ∪ (ys.toFinset.filter fun y => flagBit h (slots y) t (w y)) ∧
      r.queries ≤ k*ys.length ∧ r.bits = 0 := by
  induction ys generalizing F with
  | nil => simp [flagColumns,run]
  | cons y ys ih =>
    simp only [flagColumns,tally_run,Nat.zero_add,count_hits]
    have hcount : (List.ofFn (w y)).countP (fun z => (slots y z).isSome) ≤ k :=
      List.countP_le_length.trans_eq (List.length_ofFn (f := w y))
    by_cases hc : t*k ≤ 128*D*hits (badSet h (slots y)) (w y)
    · obtain ⟨hv,hq,hb⟩ := ih (insert y F)
      simp only [if_pos hc,List.toFinset_cons,filter_insert,List.length_cons,Nat.mul_succ]
      simp [flagBit,hc] at hv ⊢
      exact ⟨hv,Nat.add_le_add hq hcount,hb⟩
    · obtain ⟨hv,hq,hb⟩ := ih F
      simp only [if_neg hc,List.toFinset_cons,filter_insert,List.length_cons,Nat.mul_succ]
      simp [flagBit,hc] at hv ⊢
      exact ⟨hv,Nat.add_le_add hq hcount,hb⟩

def columns (R : Finset ℕ) (rev : Bool) := R.image (a.code (!rev))

def ordinaryScreen (R : Finset ℕ) (hr : R ⊆ a.allSlots) (q t : ℕ) {k : ℕ} (w : ℕ → Tape k (Fin a.width)) :=
  (flagColumns (a.columnSlot R hr false q) t w (sortRows (a.columns R false)) ∅).bind
    (fun F => Program.done (R.filter fun j => a.code true j ∉ F))

def screeningRemainder (h : Hidden G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (q t : ℕ) {k : ℕ}
    (w : ℕ → Tape k (Fin a.width)) :=
  R.filter fun j => flagBit h (a.columnSlot R hr false q (a.code true j)) t (w (a.code true j)) = false

theorem ordinaryScreen_run (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) (R : Finset ℕ)
    (hr : R ⊆ a.allSlots) (q t : ℕ) {k : ℕ} (w : ℕ → Tape k (Fin a.width)) :
    let r := run h tape (a.ordinaryScreen R hr q t w) i
    r.value = a.screeningRemainder h R hr q t w ∧ r.queries ≤ k*(a.columns R false).card ∧ r.bits = 0 := by
  have hh := flagColumns_run h tape i (a.columnSlot R hr false q) t w (sortRows (a.columns R false)) ∅
  simp only [sortRows,Finset.sort_toFinset,Finset.length_sort,empty_union] at hh
  simp only [ordinaryScreen,run_bind,run,Nat.add_zero,sortRows,hh.1]
  refine ⟨?_,hh.2⟩
  ext j
  by_cases hj : j ∈ R
  · have hc : a.code true j ∈ a.columns R false := mem_image_of_mem _ hj
    simp [screeningRemainder,hj,hc]
  · simp [screeningRemainder,hj]

theorem flag_errors {D k : ℕ} (hD : 0 < D) (h : Hidden G) (slots : Slots G (Fin D)) (t : ℕ) :
    let b := (badSet h slots).card
    let ε := Real.exp (-(k:ℝ)*(t/(96*D:ℝ))/80)
    (256*b ≤ t → average (fun w : Tape k (Fin D) => if flagBit h slots t w then (1:ℝ) else 0) ≤ ε) ∧
    (t ≤ 2*b → average (fun w : Tape k (Fin D) => if flagBit h slots t w then (0:ℝ) else 1) ≤ ε) := by
  letI : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  let S := badSet h slots
  let z : ℝ := t/(96*D:ℝ)
  have hd : (0:ℝ) < D := by positivity
  have hz : 0 ≤ z := by positivity
  have hp : 0 ≤ mass S := by unfold mass; positivity
  have hp' : mass S ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast card_le_univ S)
  have hpval : mass S = (S.card:ℝ)/D := by simp [mass]
  have hthr (b : ℕ) : t*k ≤ 128*D*b ↔ (3/4:ℝ)*z*k ≤ b := by
    have he : (3/4:ℝ)*z*k = t*k/(128*D:ℝ) := by dsimp [z]; ring
    rw [he, div_le_iff₀ (by positivity), mul_comm (b:ℝ)]; exact_mod_cast Iff.rfl
  constructor
  · intro hs
    have hsmall : mass S ≤ z/2 := by
      rw [hpval]; dsimp [z]; rw [div_div,div_le_div_iff₀ hd (by positivity)]
      have hh : 256*(S.card:ℝ) ≤ t := by exact_mod_cast hs
      nlinarith [mul_le_mul_of_nonneg_right hh hd.le,mul_nonneg (Nat.cast_nonneg S.card (α := ℝ)) hd.le]
    have hh := Screening.mask_false_positive hp hp' hsmall k
    rw [← average_hits_bin S] at hh
    simpa only [flagBit,decide_eq_true_eq,hthr] using hh
  · intro hs
    have hlarge : z ≤ mass S := by
      rw [hpval]; dsimp [z]; rw [div_le_div_iff₀ (by positivity) hd]
      have hh : (t:ℝ) ≤ 2*S.card := by exact_mod_cast hs
      nlinarith [mul_le_mul_of_nonneg_right hh hd.le,mul_nonneg (Nat.cast_nonneg S.card (α := ℝ)) hd.le]
    have hh := Screening.mask_false_negative hp hp' hz hlarge k
    rw [← average_hits_bin S] at hh
    apply (average_mono _ _ ?_).trans hh
    intro w
    simp only [flagBit,decide_eq_true_eq,hthr]
    change (if (3/4:ℝ)*z*k ≤ hits S w then 0 else 1) ≤ (if (hits S w:ℝ) ≤ (3/4:ℝ)*z*k then 1 else 0)
    by_cases hh' : (3/4:ℝ)*z*k ≤ hits S w
    · simp only [hh',if_true]; split <;> norm_num
    · simp [hh', (lt_of_not_ge hh').le]

end OptimalSorting.Incidences.Array
