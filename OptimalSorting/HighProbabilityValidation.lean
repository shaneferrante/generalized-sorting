import OptimalSorting.PartialProgram
import OptimalSorting.Mask
import OptimalSorting.PairParameters

/-! Validate a frozen list of edge predictions by sampling its entries uniformly.
The acceptance threshold is three quarters of the stated error allowance. -/
namespace OptimalSorting.HighProbability
open Model FiniteProgram SampleCount PairParameters Phases
variable {n : ℕ} {G : Graph n} {m : ℕ}

def validationSlots (entries : Fin m → Edge G × Bool) : Mask.Slots G (Fin m) :=
  fun j => some (entries j)

def validate (entries : Fin m → Edge G × Bool) (allowance : ℕ) : FiniteProgram G Bool :=
  if hm : allowance < m then
    let draws := maskDraws n m allowance
    ((slot m (by omega)).vector draws).bind fun w =>
      (ofFixed (fun _ => false) (Mask.positive (validationSlots entries) allowance w) 0).map (!·)
  else .done true

def validationErrors (h : Hidden G) (entries : Fin m → Edge G × Bool) :=
  (Mask.badSet h (validationSlots entries)).card

theorem validation_queries (h : Hidden G) (entries : Fin m → Edge G × Bool) (t : ℕ) :
    cost h (validate entries t) = if t < m then (maskDraws n m t : ℝ) else 0 := by
  unfold validate
  split
  next hm =>
    letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
    rw [cost, eval_bind, uniform_vector (uniform_slot _ _) _]
    simp [FiniteProgram.map, eval_bind, eval_fixed, Mask.positive_run, validationSlots,
      eval, average_const]
  next hm => simp [cost,eval]

theorem validation_probability (h : Hidden G) (entries : Fin m → Edge G × Bool) (t : ℕ)
    (ht : 0 < t) :
    mean h (validate entries t) (fun accept =>
      if (accept = false ∧ 2 * validationErrors h entries < t) ∨
          (accept = true ∧ t < validationErrors h entries) then (1:ℝ) else 0) ≤ rare n := by
  unfold validate
  split
  next hm =>
    letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
    rw [mean,eval_bind,uniform_vector (uniform_slot _ _) _]
    simp only [FiniteProgram.map,eval_bind,eval_fixed,zero_mul,zero_add,eval,
      Bool.not_eq_false',Bool.not_eq_true']
    exact (Mask.inaccurate_probability h (fun _ => false) 0 (by omega : 0 < m)
      (validationSlots entries) t (maskDraws n m t)).trans (mask_tail n m t (by omega) ht)
  next hm =>
    have err : validationErrors h entries ≤ m := by
      simpa using Finset.card_le_univ (Mask.badSet h (validationSlots entries))
    simp [mean,eval,show ¬t < validationErrors h entries by omega,rare]
    positivity

/-- Linear worst-case sample cost under the density-dependent allowance.
Every draw probes one actual member of the frozen list. -/
theorem validation_draw_bound {t : ℕ} (ht : 0 < t) (affordable : m * L n ≤ n * t) :
    maskDraws n m t ≤ 2240*n := by
  apply (ceilDiv_le_iff_le_mul ht).mpr
  nlinarith only [Nat.mul_le_mul_left 2240 affordable]

end OptimalSorting.HighProbability
