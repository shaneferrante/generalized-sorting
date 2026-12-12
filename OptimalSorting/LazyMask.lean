import OptimalSorting.Mask
import OptimalSorting.SampledSearch

/-! The mask tapes are fixed while the witness tapes are averaged. A column's mask
is evaluated only after a bad probe. Reusing that tape gives the same bit on each visit. -/
namespace OptimalSorting.SearchProgram.Layout
open Finset Model SampleCount Mask
variable {n : ℕ} {G : Graph n} (p : Layout G)

def maskDraws {α : Type} {D k : ℕ} (realSlots : Finset ℕ)
    (masks : ℕ → Slots G (Fin D)) (t : ℕ) (tapes : ℕ → Tape k (Fin D))
    (finish : Finset ℕ → Program G α) : List ℕ → Finset ℕ → Program G α
  | [], I => finish I
  | j::js, I =>
    match p.slot realSlots j with
    | none => maskDraws realSlots masks t tapes finish js I
    | some (e,a) => .ask e fun b =>
      if b = a then maskDraws realSlots masks t tapes finish js I
      else
        tally (masks (p.col j)) (fun count =>
          maskDraws realSlots masks t tapes finish js
            (if 3*t*k ≤ 4*D*count then I else insert j I))
          (List.ofFn (tapes (p.col j))) 0

def negativeMask (h : Hidden G) {D k : ℕ} (masks : ℕ → Slots G (Fin D)) (t : ℕ)
    (tapes : ℕ → Tape k (Fin D)) (y : ℕ) :=
  decide (4*D*CrossCost.hits (Mask.badSet h (masks y)) (tapes y) < 3*t*k)

/-- For each fixed pair of tapes, replacing lazy mask evaluations by their bits
preserves the output. The overhead is at most k per real bad witness draw. -/
theorem maskDraws_run {α : Type} (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) {D k : ℕ}
    (realSlots : Finset ℕ) (masks : ℕ → Slots G (Fin D)) (t : ℕ) (tapes : ℕ → Tape k (Fin D))
    (finish : Finset ℕ → Program G α) (js : List ℕ) (I : Finset ℕ) :
    let a := run h tape (p.maskDraws realSlots masks t tapes finish js I) i
    let b := run h tape (p.draws realSlots (negativeMask h masks t tapes) finish js I) i
    a.value = b.value ∧ a.bits = b.bits ∧ a.queries ≤ b.queries+k*js.countP (Mask.bad h (p.slot realSlots)) := by
  induction js generalizing I with
  | nil => simp [maskDraws,draws]
  | cons j js ih =>
    cases hs : p.slot realSlots j with
    | none => simpa [maskDraws,draws,hs,Mask.bad] using ih I
    | some ea =>
      obtain ⟨e,a⟩ := ea
      by_cases he : h.answer e = a
      · obtain ⟨hv,hb,hq⟩ := ih I
        simp [maskDraws,draws,hs,run,he,Mask.bad]
        exact ⟨hv,hb,by omega⟩
      · let y := p.col j
        let xs := List.ofFn (tapes y)
        let count := CrossCost.hits (Mask.badSet h (masks y)) (tapes y)
        let more := xs.countP (fun u => ((masks y) u).isSome)
        have hm : more ≤ k := List.countP_le_length.trans_eq (List.length_ofFn (f := tapes y))
        have hcost (acc : Finset ℕ) :
            (run h tape (p.maskDraws realSlots masks t tapes finish js acc) i).queries + more + 1 ≤
              (run h tape (p.draws realSlots (negativeMask h masks t tapes) finish js acc) i).queries+1 +
              k*((js.countP (Mask.bad h (p.slot realSlots)))+1) := by
          rw [Nat.mul_add,Nat.mul_one]
          have := (ih acc).2.2
          omega
        have hbad : Mask.bad h (p.slot realSlots) j = true := by simp [Mask.bad,hs,he]
        simp only [maskDraws,hs,run,if_neg he,tally_run,Nat.zero_add,count_hits,draws,
          bne_iff_ne.mpr he,Bool.true_and,List.countP_cons,hbad]
        by_cases hc : 3*t*k ≤ 4*D*count
        · have hn : negativeMask h masks t tapes y = false := decide_eq_false (Nat.not_lt.mpr hc)
          have hc' : 3*t*k ≤ 4*D*CrossCost.hits (Mask.badSet h (masks (p.col j))) (tapes (p.col j)) := hc
          have hn' : negativeMask h masks t tapes (p.col j) = false := hn
          simp only [if_pos hc',hn',Bool.false_eq_true,if_false]
          exact ⟨(ih I).1,(ih I).2.1,hcost I⟩
        · have hn : negativeMask h masks t tapes y = true := decide_eq_true (Nat.lt_of_not_ge hc)
          have hc' : ¬ 3*t*k ≤ 4*D*CrossCost.hits (Mask.badSet h (masks (p.col j))) (tapes (p.col j)) := hc
          have hn' : negativeMask h masks t tapes (p.col j) = true := hn
          simp only [if_neg hc',hn',if_true]
          exact ⟨(ih (insert j I)).1,(ih (insert j I)).2.1,hcost (insert j I)⟩

end OptimalSorting.SearchProgram.Layout
