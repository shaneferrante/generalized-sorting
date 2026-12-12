import OptimalSorting.RepairEstimate

namespace OptimalSorting.FiniteProgram
open Model Finset SampleCount
variable {n : ℕ} {G : Graph n} {α : Type}

/-- All leaves reached with this oracle and any sequence of legal draws. -/
def Sure (h : Hidden G) (P : α → Prop) : FiniteProgram G α → Prop
  | .done x => P x
  | .ask e k => Sure h P (k (h.answer e))
  | .draw _ _ k => ∀ x, Sure h P (k x)

theorem mean_nonneg (h : Hidden G) (p : FiniteProgram G α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ mean h p f := by
  rw [← mean_const h p 0]; exact eval_mono h 0 _ _ hf p

theorem sure_iff (h : Hidden G) (P : α → Prop) [DecidablePred P] (p : FiniteProgram G α) :
    Sure h P p ↔ mean h p (fun z => if P z then (0:ℝ) else 1) = 0 := by
  let f := fun z => if P z then (0:ℝ) else 1
  induction p with
  | done a => by_cases ha : P a <;> simp [Sure,mean,eval,ha]
  | ask e k ih => simpa only [Sure,mean,eval,zero_add] using ih (h.answer e)
  | draw d hd k ih =>
    change (∀ i, Sure h P (k i)) ↔ (∑ i, mean h (k i) f)/(Fintype.card (Fin d):ℝ) = 0
    have hpos : (Fintype.card (Fin d):ℝ) ≠ 0 := by simp; omega
    rw [div_eq_zero_iff]; simp only [hpos,or_false]
    rw [sum_eq_zero_iff_of_nonneg (fun i _ => mean_nonneg h (k i) f (by intro x; dsimp [f]; split <;> norm_num))]
    simp only [mem_univ,true_implies]; exact forall_congr' ih

end OptimalSorting.FiniteProgram

namespace OptimalSorting
open Model FiniteProgram Schedule Repair Phases

def idealSort {n : ℕ} (G : Graph n) : FiniteProgram G (List (Vertex n)) :=
  if 2 ≤ n then (complete (allEdges G)).bind recover
  else ofFixed (fun _ => false) (fallback G) 0

def idealQueryFactor := phaseQueries+pendingFactor+2*phaseErrors+32

theorem ideal_sorting {n : ℕ} (G : Graph n) (h : Hidden G) :
    Sure h (· = h.order) (idealSort G) ∧ cost h (idealSort G) ≤ idealQueryFactor*n*L n := by
  rw [sure_iff]
  by_cases hn : 2 ≤ n
  · let front := complete (allEdges G)
    have hlocal (pred : Edge G → Bool) := recover_estimate h pred hn
    obtain ⟨hc,he⟩ := complete_prediction h (allEdges G) hn
    rw [idealSort,if_pos hn,mean_bind,cost_bind]
    constructor
    · simp_rw [(hlocal _).2]; exact mean_const ..
    · have hh := eval_mono h 0 _ _ (fun pred => (hlocal pred).1) front
      change mean h front _ ≤ mean h front _ at hh
      rw [mean_add,mean_scale,mean_const] at hh
      change cost h front + mean h front _ ≤ _
      change cost h front ≤ _ at hc
      change mean h front _ ≤ _ at he
      unfold idealQueryFactor; push_cast at hc ⊢; linarith only [hh,hc,he]
  · rw [idealSort,if_neg hn,mean,cost,eval_fixed,eval_fixed,fallback_exact]
    simp only [ite_true,zero_mul,add_zero,one_mul]
    have hn' : n ≤ 1 := by omega
    have hl : 1 ≤ L n := by
      have hh := Nat.le_pow_clog (by decide : 1 < 2) (n+2)
      change n+2 ≤ 2^(L n) at hh
      by_contra! hh'; rw [show L n = 0 by omega,pow_zero] at hh; omega
    have hf : G.edges.length ≤ n^2 := by
      have hsz := Partial.edge_count (allEdges G)
      simpa only [allEdges,List.toFinset_card_of_nodup G.nodup.attach,List.length_attach] using hsz
    have hsize : n^2 ≤ n := by interval_cases n <;> decide
    have ha : n ≤ idealQueryFactor*n*L n :=
      (Nat.le_mul_of_pos_left _ (show 0 < idealQueryFactor by unfold idealQueryFactor; omega)).trans
        (Nat.le_mul_of_pos_right _ hl)
    refine ⟨trivial,?_⟩
    exact_mod_cast (hf.trans hsize).trans ha

end OptimalSorting
