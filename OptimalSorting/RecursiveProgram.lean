import OptimalSorting.Support
import OptimalSorting.RefinementErrors

namespace OptimalSorting.RecursiveProgram
open Finset Model FiniteProgram Dense
variable {n : ℕ} {G : Graph n} {E : Type} [DecidableEq E]

abbrev Result (F : Finset E) := {U : Finset E // U ⊆ F}
abbrev Node (G : Graph n) (E : Type) := ℕ → Finset E → FiniteProgram G (Finset E)

/-- At the second call the input is precisely the held subset returned by the
first child, with both inclusions carried by its type. -/
def visit (node : Node G E) : (r : ℕ) → (F : Finset E) → FiniteProgram G (Result F)
  | 0, _ => .done ⟨∅,empty_subset _⟩
  | r+1, F => (node (r+1) F).bind fun J =>
    let U := F \ J
    (visit node r U).bind fun A => (visit node r A.val).map fun B =>
      ⟨(F ∩ J) ∪ B.val,union_subset inter_subset_left (B.property.trans (A.property.trans sdiff_subset))⟩

theorem cardinal_bound (h : Hidden G) (node : Node G E) (root : Finset E) (S : ℝ) (hS : 0 ≤ S)
    (H : ℕ) (hnode : ∀ i < H, ∀ F, F ⊆ root → mean h (node (i+1) F) (fun J => (J.card:ℝ)) ≤ F.card/(4*Q (i+1):ℝ)+S)
    (r : ℕ) (F : Finset E) (hF : F ⊆ root) (hr : r ≤ H) :
    mean h (visit node r F) (fun Y => (Y.val.card:ℝ)) ≤ F.card/(2*Q r:ℝ)+(2*(B r:ℝ)-1)*S := by
  induction r generalizing F with
  | zero => simp [visit,mean,eval,Q,B]; positivity
  | succ r ih =>
    let d := 1/(2*Q r:ℝ)
    let a := (2*(B r:ℝ)-1)*S
    have hq : (1:ℝ) ≤ Q r := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ Q r)
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hd1 : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have ha : 0 ≤ a := by
      have hb : (1:ℝ) ≤ B r := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ B r)
      exact mul_nonneg (by linarith) hS
    let size := fun {F : Finset E} (Y : Result F) => (Y.val.card:ℝ)
    let future := fun (J : Finset E) =>
      ((visit node r (F \ J)).bind fun A => (visit node r A.val).map fun B => (F ∩ J) ∪ B.val)
    have hf (J : Finset E) : mean h (future J) (fun Z => (Z.card:ℝ)) ≤ J.card + (d*(d*F.card+a)+a) := by
      let U := F \ J
      have hu : U ⊆ root := sdiff_subset.trans hF
      have hleft : mean h (visit node r U) size ≤ d*F.card+a :=
        (ih U hu (by omega)).trans (by dsimp only [d,a]; rw [one_div_mul_eq_div]; gcongr; exact (sdiff_subset : F \ J ⊆ F))
      have hright (A : Result U) : mean h ((visit node r A.val).map fun B => (F ∩ J) ∪ B.val) (fun z => (z.card:ℝ)) ≤
          J.card + (d*size A+a) := by
        rw [mean_map]
        have hp (B : Result A.val) : (((F ∩ J) ∪ B.val).card:ℝ) ≤ J.card + size B := by
          change (((F ∩ J) ∪ B.val).card:ℝ) ≤ J.card+B.val.card
          exact_mod_cast (card_union_le (F ∩ J) B.val).trans (Nat.add_le_add_right (card_le_card (inter_subset_right : F ∩ J ⊆ J)) _)
        have hh := eval_mono h 0 _ _ hp (visit node r A.val)
        change mean h _ _ ≤ mean h _ _ at hh
        rw [mean_add,mean_const] at hh
        apply hh.trans; apply add_le_add_left
        simpa only [d,a,size,one_div_mul_eq_div] using ih A.val (A.property.trans hu) (by omega)
      have hh := eval_mono h 0 _ _ hright (visit node r U)
      change mean h _ _ ≤ mean h _ _ at hh
      rw [mean_add,mean_const,mean_add,mean_scale,mean_const] at hh
      rw [show future J = _ from rfl,mean_bind]
      exact hh.trans (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hleft hd) _) _)
    have hh := eval_mono h 0 _ _ hf (node (r+1) F)
    change mean h _ _ ≤ mean h _ _ at hh
    rw [mean_add,mean_const] at hh
    have he : d*d = 1/(4*Q (r+1):ℝ) := by dsimp [d]; rw [Q_succ,Nat.cast_mul]; ring
    have he' : d*(d*F.card+a)+a = F.card/(4*Q (r+1):ℝ)+d*a+a := by rw [mul_add,← mul_assoc,he]; ring
    have hb : (2*(B (r+1):ℝ)-1)*S = 2*a+S := by dsimp [a,B]; push_cast; ring
    rw [he'] at hh
    rw [hb,show (F.card:ℝ)/(2*Q (r+1)) = 2*(F.card/(4*Q (r+1):ℝ)) by ring]
    simp only [future,mean_bind,mean_map] at hh
    simp only [visit,mean_bind,mean_map]
    linarith only [hh,hnode r (by omega) F hF,mul_le_mul_of_nonneg_right hd1 ha]

theorem query_bound (h : Hidden G) (node : Node G E) (root : Finset E) (c : ℝ)
    (H : ℕ) (hnode : ∀ i < H, ∀ F, F ⊆ root → cost h (node (i+1) F) ≤ c)
    (r : ℕ) (F : Finset E) (hF : F ⊆ root) (hr : r ≤ H) : cost h (visit node r F) ≤ ((B r:ℝ)-1)*c := by
  induction r generalizing F with
  | zero => simp [B,visit,cost,eval]
  | succ r ih =>
    let a := ((B r:ℝ)-1)*c
    have hp (J : Finset E) :
        cost h ((visit node r (F \ J)).bind fun A => (visit node r A.val).map fun B =>
          (⟨(F ∩ J) ∪ B.val,union_subset inter_subset_left (B.property.trans (A.property.trans sdiff_subset))⟩ : Result F)) ≤ a+a := by
      let U := F \ J
      have hu : U ⊆ root := sdiff_subset.trans hF
      rw [cost_bind]; simp_rw [cost_map]
      have hh := (eval_mono h 0 _ (fun _ => a) (fun A : Result U => ih A.val (A.property.trans hu) (by omega)) _).trans_eq
        (mean_const h (visit node r U) a)
      exact add_le_add (ih U hu (by omega)) hh
    rw [visit,cost_bind]
    have hh := (eval_mono h 0 _ _ hp _).trans_eq (mean_const h (node (r+1) F) _)
    exact (add_le_add (hnode r (by omega) F hF) hh).trans_eq (by dsimp [a,B]; push_cast; ring)

end OptimalSorting.RecursiveProgram
