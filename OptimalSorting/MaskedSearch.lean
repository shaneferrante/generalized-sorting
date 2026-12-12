import OptimalSorting.ColumnSlots
import OptimalSorting.Program

namespace OptimalSorting.Incidences.Array
open Finset Model SearchProgram Layout SampleCount CrossCost Mask
variable {n : ℕ} {G : Graph n} (a : Array G)

def masked (R P : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (q t K : ℕ) {k N : ℕ} (mt : ℕ → Tape k (Fin a.width)) (w : Tape N P) :=
  let p := a.layout R hr rev q
  p.maskDraws R (a.columnSlot R hr rev q) t mt (fun I => p.search I K) (sampleList w) ∅

def allBad (h : Hidden G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool) (q : ℕ) :=
  (a.layout R hr rev q).eligible h R a.allSlots (fun _ => true)

/-- With mask tapes fixed, only real bad draws pay the extra k mask probes. -/
theorem masked_run (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (rev : Bool) (q t K : ℕ) {k N : ℕ}
    (mt : ℕ → Tape k (Fin a.width)) (w : Tape N P) :
    let p := a.layout R hr rev q
    let neg := negativeMask h (a.columnSlot R hr rev q) t mt
    let I := observed P w ∩ p.eligible h R P neg
    let b := run h tape (p.search I K) i
    let r := run h tape (a.masked R P hr rev q t K mt w) i
    r.value = b.value ∧ r.bits = b.bits ∧ r.queries ≤
      b.queries+N+k*hits (univ.filter fun j : P => j.val ∈ a.allBad h R hr rev q) w := by
  let p := a.layout R hr rev q
  let m := a.columnSlot R hr rev q
  let neg := negativeMask h m t mt
  let f := fun I => p.search I K
  have hs := p.maskDraws_run h tape i R m t mt f (sampleList w) ∅
  have hP : (sampleList w).toFinset ⊆ P := by
    intro j hj; obtain ⟨v,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hj); exact (w v).property
  have hd := p.draws_run h tape i R P neg f (sampleList w) ∅ hP
  simp only [sampleList_set,empty_union,show (sampleList w).length = N by simp [sampleList]] at hd
  have hcount : (sampleList w).countP (bad h (p.slot R)) =
      hits (univ.filter (fun j : P => j.val ∈ a.allBad h R hr rev q)) w := by
    let s : Slots G P := fun j => p.slot R j.val
    have he : badSet h s = univ.filter (fun j : P => j.val ∈ a.allBad h R hr rev q) := by
      ext j; simp only [badSet,mem_filter,mem_univ,true_and]; exact a.bad_at h R hr rev q j
    rw [← he,← count_hits]
    change (List.ofFn (Subtype.val ∘ w)).countP _ = _
    rw [← List.map_ofFn (f := w) (g := Subtype.val), List.countP_map]; rfl
  rw [hcount] at hs
  exact ⟨hs.1.trans hd.1,hs.2.1.trans hd.2.1,hs.2.2.trans (Nat.add_le_add_right hd.2.2 _)⟩

theorem masked_loss (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) (R P : Finset ℕ) (hr : R ⊆ a.allSlots)
    (hP : P.Nonempty) (rev : Bool) (q t K N : ℕ) (hK : 0 < K) (hN : 0 < N) {k : ℕ}
    (mt : ℕ → Tape k (Fin a.width)) :
    let p := a.layout R hr rev q
    let neg := negativeMask h (a.columnSlot R hr rev q) t mt
    let E := p.eligible h R P neg
    let μ := (N:ℝ)*(E.card/(P.card:ℝ))
    average (fun w : Tape N P => (p.reportLoss E (run h tape (a.masked R P hr rev q t K mt w) i).value : ℝ)) ≤
      28*(P.card/(N:ℝ))*K*(1+Real.log (4+μ/K)) := by
  have hh := a.physical_sampled_loss h tape i R P hr hP rev q
    (negativeMask h (a.columnSlot R hr rev q) t mt) K N hK hN
  simp only [Layout.sampled_value] at hh
  simp only [(a.masked_run h tape i R P hr rev q t K mt _).1]
  exact hh

end OptimalSorting.Incidences.Array
