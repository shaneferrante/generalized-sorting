import OptimalSorting.Screening
import OptimalSorting.CrossCost
import OptimalSorting.Model

namespace OptimalSorting.Mask
open Finset Model SampleCount CrossCost
variable {n : ℕ} {G : Graph n} {ι : Type} [DecidableEq ι]

/-- A blank is free and a real draw reveals one legal comparison. The Boolean in
the slot is the predicted physical answer, including when the search is transposed. -/
abbrev Slots (G : Graph n) (ι : Type) := ι → Option (Edge G × Bool)

def bad (h : Hidden G) (s : Slots G ι) (u : ι) := match s u with
  | none => false
  | some (e,a) => h.answer e != a

def tally {α : Type} (s : Slots G ι) (finish : ℕ → Program G α) : List ι → ℕ → Program G α
  | [], k => finish k
  | u::us, k =>
    match s u with
    | none => tally s finish us k
    | some (e,a) => .ask e fun b => tally s finish us (k + if b = a then 0 else 1)

omit [DecidableEq ι] in
theorem tally_run {α : Type} (h : Hidden G) (tape : ℕ → Bool) (i : ℕ)
    (s : Slots G ι) (finish : ℕ → Program G α) (xs : List ι) (k : ℕ) :
    let r := run h tape (finish (k + xs.countP (bad h s))) i
    run h tape (tally s finish xs k) i =
      ⟨r.value,r.queries + xs.countP (fun u => (s u).isSome),r.bits⟩ := by
  induction xs generalizing k with
  | nil => simp [tally]
  | cons u us ih =>
    cases hs : s u with
    | none => simp [tally,hs,bad,ih]
    | some ea =>
      obtain ⟨e,a⟩ := ea
      by_cases hb : h.answer e = a
      · simp [tally,hs,bad,run,hb,ih,Nat.add_assoc]
      · simp [tally,hs,bad,run,hb,ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

def badSet [Fintype ι] (h : Hidden G) (s : Slots G ι) := univ.filter (bad h s · = true)

theorem count_hits [Fintype ι] (h : Hidden G) (s : Slots G ι) {k : ℕ} (w : Tape k ι) :
    (List.ofFn w).countP (bad h s) = hits (badSet h s) w := by
  rw [hits,card_filter]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.countP_cons,Fin.sum_univ_succ,ih]
    simp [badSet,Nat.add_comm]

/-- The returned bit is positive at equality, as specified in Section 5. -/
def positive {D k : ℕ} (s : Slots G (Fin D)) (t : ℕ) (w : Tape k (Fin D)) : Program G Bool :=
  tally s (fun b => .done (decide (3*t*k ≤ 4*D*b))) (List.ofFn w) 0

theorem positive_run (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) {D k : ℕ}
    (s : Slots G (Fin D)) (t : ℕ) (w : Tape k (Fin D)) :
    run h tape (positive s t w) i =
      ⟨decide (3*t*k ≤ 4*D*hits (badSet h s) w),(List.ofFn w).countP (fun u => (s u).isSome),0⟩ := by
  simp [positive,tally_run,run,count_hits]

theorem average_hits_bin {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (S : Finset α) (k : ℕ) (f : ℕ → ℝ) :
    average (fun w : Tape k α => f (hits S w)) = bin (mass S) k f := by
  induction k generalizing f with
  | zero => simp [hits,bin,average]
  | succ k ih =>
    rw [average_cons]
    have hcase (u : α) :
        average (fun w : Tape k α => f (hits S (Fin.cons u w))) =
          (if u ∈ S then (1:ℝ) else 0)*bin (mass S) k (fun j => f (j+1)) +
          (1-(if u ∈ S then (1:ℝ) else 0))*bin (mass S) k f := by
      by_cases hu : u ∈ S
      · simpa [hits_cons,hu,Nat.add_comm 1] using ih (fun j => f (j+1))
      · simp [hits_cons,hu,ih]
    simp only [hcase,bin]
    let x := bin (mass S) k (fun j => f (j+1))
    let y := bin (mass S) k f
    have he (u : α) : (if u ∈ S then (1:ℝ) else 0)*x+(1-(if u ∈ S then (1:ℝ) else 0))*y =
        (x-y)*(if u ∈ S then (1:ℝ) else 0)+y := by ring
    change average (fun u : α => (if u ∈ S then (1:ℝ) else 0)*x + (1-(if u ∈ S then (1:ℝ) else 0))*y) = _
    simp only [he,average_add,average_mul,indicator_mean,average_const]
    dsimp only [x,y]; ring

theorem inaccurate_probability (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) {D : ℕ} (hD : 0 < D)
    (s : Slots G (Fin D)) (t k : ℕ) :
    let b := (badSet h s).card
    average (fun w : Tape k (Fin D) =>
      let pos := (run h tape (positive s t w) i).value
      if (pos = true ∧ 2*b < t) ∨ (pos = false ∧ t < b) then (1:ℝ) else 0) ≤
      Real.exp (-(k:ℝ)*(t/(D:ℝ))/80) := by
  letI : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  let S := badSet h s
  let b := S.card
  let s₀ : ℝ := t/(D:ℝ)
  have hd : (0:ℝ) < D := by positivity
  have hp : 0 ≤ mass S := by unfold mass; positivity
  have hp' : mass S ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast card_le_univ S)
  have he : mass S = (b:ℝ)/D := by simp [mass,b]
  have hthr (j : ℕ) : 3*t*k ≤ 4*D*j ↔ (3/4:ℝ)*s₀*k ≤ j := by
    dsimp only [s₀]; rw [show (3/4:ℝ)*(t/D)*k = (3*t*k)/(4*D) by ring,div_le_iff₀ (by positivity)]
    rw [mul_comm (j:ℝ)]; exact_mod_cast Iff.rfl
  simp only [positive_run,decide_eq_true_eq,decide_eq_false_iff_not]
  change average (fun w : Tape k (Fin D) =>
    if (3*t*k ≤ 4*D*hits S w ∧ 2*b < t) ∨ (¬3*t*k ≤ 4*D*hits S w ∧ t < b)
    then (1:ℝ) else 0) ≤ Real.exp (-(k:ℝ)*s₀/80)
  have hbin := average_hits_bin S k (fun j =>
    if (3*t*k ≤ 4*D*j ∧ 2*b<t) ∨ (¬3*t*k ≤ 4*D*j ∧ t<b) then (1:ℝ) else 0)
  rw [hbin]
  by_cases hlo : 2*b < t
  · have hn : ¬t < b := by omega
    have hsmall : mass S ≤ s₀/2 := by
      rw [he]; dsimp [s₀]; rw [div_div]; apply (div_le_div_iff₀ hd (by positivity)).mpr
      have hh : 2*(b:ℝ) ≤ t := by exact_mod_cast hlo.le
      nlinarith [mul_le_mul_of_nonneg_right hh hd.le]
    simp only [hlo,hn,and_true,and_false,or_false,hthr]
    exact Screening.mask_false_positive hp hp' hsmall k
  · by_cases hhi : t < b
    · have hlarge : s₀ ≤ mass S := by rw [he]; exact div_le_div_of_nonneg_right (by exact_mod_cast hhi.le) hd.le
      have ht := Screening.mask_false_negative hp hp' (s := s₀) (by positivity) hlarge k
      apply (bin_mono _ hp hp' _ _ _ ?_).trans ht
      intro j
      simp only [hlo,hhi,and_true,and_false,false_or,hthr,not_le]
      split
      next hj => simp [hj.le]
      next => split <;> norm_num
    · simp [hlo,hhi,bin_const]; positivity

end OptimalSorting.Mask
