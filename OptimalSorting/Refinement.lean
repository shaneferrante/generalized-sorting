import OptimalSorting.Scales
import OptimalSorting.CrossCost

/-! Section 7 of Generalized_Sorting_II-3. Each internal call holds a single set.
A cap failure or a low-density stop holds the entire input, so its remainder is empty.
All expectations in the node hypotheses are taken at entry to the same block. -/
namespace OptimalSorting.Refinement
open Finset SampleCount Dense

variable {E : Type*} [DecidableEq E]

structure Result (E : Type*) where
  held : Finset E
  queries : ℕ

abbrev Filter (E : Type*) := ℕ → ℕ → Finset E → Result E

/-- A fixed execution of the two-child filter. The address v identifies the node.
Clipping the held set to the input lets the interface safely accept an empty call. -/
def visit (step : Filter E) : ℕ → ℕ → Finset E → Result E
  | 0, _, _ => ⟨∅,0⟩
  | r+1, v, F =>
    let s := step (r+1) v F
    let J := F ∩ s.held
    let a := visit step r (2*v) (F \ J)
    let b := visit step r (2*v+1) a.held
    ⟨J ∪ b.held, s.queries + a.queries + b.queries⟩

theorem visit_subset (step : Filter E) (r v : ℕ) (F : Finset E) :
    (visit step r v F).held ⊆ F := by
  induction r generalizing F v with
  | zero => exact empty_subset _
  | succ r ih =>
    exact union_subset inter_subset_left ((ih _ _).trans ((ih _ _).trans sdiff_subset))

/-- The first and second child's committed inputs partition the parent's commitments. -/
theorem committed_split (step : Filter E) (r v : ℕ) (F : Finset E) :
    let J := F ∩ (step (r+1) v F).held
    let U := F \ J
    let a := (visit step r (2*v) U).held
    let b := (visit step r (2*v+1) a).held
    F \ (visit step (r+1) v F).held = (U \ a) ∪ (a \ b) ∧ Disjoint (U \ a) (a \ b) := by
  intro J U a b
  have ha : a ⊆ U := visit_subset ..
  have hb : b ⊆ a := visit_subset ..
  change F \ (J ∪ b) = (U \ a) ∪ (a \ b) ∧ _
  constructor
  · ext x
    have h1 : x ∈ a → x ∈ U := fun h => ha h
    have h2 : x ∈ b → x ∈ a := fun h => hb h
    simp only [U, mem_sdiff, mem_union] at *
    tauto
  · exact disjoint_left.mpr (fun _ h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1)

variable {Ω : Type*} [Fintype Ω]

noncomputable def volume (F : Ω → Finset E) : ℝ := average fun w => ((F w).card : ℝ)

omit [DecidableEq E] in
theorem volume_mono {F H : Ω → Finset E} (h : ∀ w, F w ⊆ H w) : volume F ≤ volume H :=
  average_mono _ _ fun w => Nat.cast_le.mpr (card_le_card (h w))

theorem volume_union (F H : Ω → Finset E) :
    volume (fun w => F w ∪ H w) ≤ volume F + volume H := by
  rw [volume, volume, volume, ← average_add]
  exact average_mono _ _ fun w => by exact_mod_cast card_union_le (F w) (H w)

omit [DecidableEq E] in
theorem volume_empty : volume (fun _ : Ω => (∅ : Finset E)) = 0 := by simp [volume, average]

/-- Each internal hypothesis is required at its actual adaptive input. In particular,
the second child's hypothesis is at the first child's random return. -/
def OnNodes (step : Ω → Filter E) (P : ℕ → ℕ → (Ω → Finset E) → Prop) :
    ℕ → ℕ → (Ω → Finset E) → Prop
  | 0, _, _ => True
  | r+1, v, F =>
    let J := fun w => F w ∩ (step w (r+1) v (F w)).held
    let U := fun w => F w \ J w
    let Y := fun w => (visit (step w) r (2*v) (U w)).held
    P (r+1) v F ∧ OnNodes step P r (2*v) U ∧ OnNodes step P r (2*v+1) Y

noncomputable def HeldBound (step : Ω → Filter E) (S : ℝ) (r v : ℕ) (F : Ω → Finset E) : Prop :=
  volume (fun w => F w ∩ (step w r v (F w)).held) ≤ volume F / (4*Q r) + S

/-- Equation (15), including the additive slack accumulated by the actual second call. -/
theorem expected_return (step : Ω → Filter E) (S : ℝ) (hS : 0 ≤ S)
    (r v : ℕ) (F : Ω → Finset E) (h : OnNodes step (HeldBound step S) r v F) :
    volume (fun w => (visit (step w) r v (F w)).held) ≤
      volume F / (2*Q r) + (2*(B r : ℝ)-1)*S := by
  induction r generalizing F v with
  | zero =>
    have hf : 0 ≤ volume F := by unfold volume average; positivity
    change volume (fun _ : Ω => (∅ : Finset E)) ≤ _
    rw [volume_empty]; simp [B,Q]; positivity
  | succ r ih =>
    let J := fun w => F w ∩ (step w (r+1) v (F w)).held
    let U := fun w => F w \ J w
    let Y := fun w => (visit (step w) r (2*v) (U w)).held
    let Z := fun w => (visit (step w) r (2*v+1) (Y w)).held
    have hh : volume J ≤ volume F/(4*Q (r+1))+S := h.1
    have ha : volume Y ≤ volume U/(2*Q r)+(2*(B r:ℝ)-1)*S := ih _ _ h.2.1
    have hb : volume Z ≤ volume Y/(2*Q r)+(2*(B r:ℝ)-1)*S := ih _ _ h.2.2
    have hU : volume U ≤ volume F := volume_mono fun _ => sdiff_subset
    let δ := 1/(2*(Q r:ℝ))
    let a := (2*(B r:ℝ)-1)*S
    have hq : (1:ℝ) ≤ Q r := by exact_mod_cast (show 1 ≤ Q r from Nat.one_le_two_pow)
    have hbp : (1:ℝ) ≤ B r := by exact_mod_cast (show 1 ≤ B r from Nat.one_le_two_pow)
    have hd : 0 ≤ δ := by positivity
    have hd1 : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have haa : 0 ≤ a := mul_nonneg (by linarith) hS
    have hfirst : volume Y ≤ δ*volume F+a := ha.trans (by
      dsimp [δ,a]; rw [one_div_mul_eq_div]; gcongr)
    have hsecond : volume Z ≤ δ*(δ*volume F+a)+a :=
      hb.trans (by rw [show volume Y / (2*Q r) = δ*volume Y by dsimp [δ]; ring]; gcongr)
    have he : δ*δ = 1/(4*(Q (r+1):ℝ)) := by
      dsimp [δ]; rw [Q_succ, Nat.cast_mul]; ring
    have hab : (2*(B (r+1):ℝ)-1)*S = 2*a+S := by
      dsimp [a,B]; push_cast; ring
    change volume (fun w => J w ∪ Z w) ≤ _
    apply (volume_union J Z).trans
    have expand : δ*(δ*volume F+a)+a = volume F/(4*Q (r+1))+δ*a+a := by
      rw [mul_add, ← mul_assoc, he]; ring
    rw [expand] at hsecond
    rw [hab]
    have twice : volume F/(2*Q (r+1)) = 2*(volume F/(4*Q (r+1))) := by ring
    rw [twice]
    linarith [mul_le_mul_of_nonneg_right hd1 haa]

/-- A per-node expected query charge accumulates once per internal node. -/
theorem expected_queries (step : Ω → Filter E) (c : ℝ) (r v : ℕ) (F : Ω → Finset E)
    (h : OnNodes step (fun i j G => average (fun w => ((step w i j (G w)).queries : ℝ)) ≤ c) r v F) :
    average (fun w => ((visit (step w) r v (F w)).queries : ℝ)) ≤ ((B r:ℝ)-1)*c := by
  induction r generalizing v F with
  | zero => simp [visit,B,average]
  | succ r ih =>
    have h1 := ih _ _ h.2.1
    have h2 := ih _ _ h.2.2
    simp only [visit, Nat.cast_add, average_add]
    have hh := h.1
    have he : ((B (r+1):ℝ)-1)*c = c + ((B r:ℝ)-1)*c + ((B r:ℝ)-1)*c := by
      simp [B,pow_succ]; ring
    rw [he]
    exact add_le_add (add_le_add hh h1) h2

end OptimalSorting.Refinement
