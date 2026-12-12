import OptimalSorting.PhaseComposition

namespace OptimalSorting.Schedule
open Model Finset FiniteProgram Partial Incidences Phases
variable {n : ℕ} {G : Graph n}

/-- Fill the pending directions by querying their public edge list. -/
def fill (pred : Edge G → Bool) : List (Edge G) → FiniteProgram G (Edge G → Bool)
  | [] => .done pred
  | e::es => .ask e fun b => (fill pred es).map (fun f x => if x = e then b else f x)

theorem eval_fill (h : Hidden G) (pred : Edge G → Bool) (es : List (Edge G)) (c : ℝ)
    (f : (Edge G → Bool) → ℝ) : eval h c f (fill pred es) =
    c*es.length + f (fun x => if x ∈ es then h.answer x else pred x) := by
  induction es generalizing f with
  | nil => simp [fill,eval]
  | cons e es ih =>
    rw [fill,eval,FiniteProgram.map,eval_bind,ih]
    simp only [eval,List.length_cons,Nat.cast_add,Nat.cast_one]
    have he : (fun x => if x = e then h.answer e else if x ∈ es then h.answer x else pred x) =
        fun x => if x ∈ e::es then h.answer x else pred x := by
      funext x; by_cases hx : x=e <;> simp [hx]
    rw [he]; ring

def complete (F : Finset (Edge G)) : FiniteProgram G (Edge G → Bool) :=
  (stages F).bind (fun p => fill p.direction (edgeList p.pending))

def errorCount (h : Hidden G) (F : Finset (Edge G)) (pred : Edge G → Bool) :=
  (F.filter fun e => h.answer e ≠ pred e).card

/-- The complete comparison prediction constructed in Section 8. Its query
and error bounds hold at every fixed promised input, including after mixing
over all histories of the two phases. -/
theorem complete_prediction (h : Hidden G) (F : Finset (Edge G)) (hn : 2 ≤ n) :
    cost h (complete F) ≤ (phaseQueries+pendingFactor:ℕ)*n*L n ∧
    mean h (complete F) (fun p => (errorCount h F p:ℝ)) ≤ phaseErrors*n*L n := by
  obtain ⟨hv,hc,he⟩ := stages_bounds h F hn
  have hfill (p : Prediction G) : cost h (fill p.direction (edgeList p.pending)) = p.pending.card := by
    rw [cost,eval_fill,edgeList_length]; ring
  constructor
  · rw [complete,cost_bind]; simp_rw [hfill]
    exact (add_le_add hc hv).trans_eq (by push_cast; ring)
  · rw [complete,mean_bind]; apply le_trans _ he
    apply eval_mono h 0
    intro p
    rw [mean,eval_fill,zero_mul,zero_add]
    have hs : F.filter (fun e => h.answer e ≠ (if e ∈ edgeList p.pending then h.answer e else p.direction e)) =
        (F \ p.pending).filter (fun e => h.answer e ≠ p.direction e) := by
      ext e; have hm : e ∈ edgeList p.pending ↔ e ∈ p.pending := by rw [← List.mem_toFinset,edgeList_set]
      by_cases hu : e ∈ p.pending <;> simp [hm,hu]
    exact (congrArg (fun S : Finset (Edge G) => (S.card:ℝ)) hs).le

end OptimalSorting.Schedule
