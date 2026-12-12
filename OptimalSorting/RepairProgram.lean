import OptimalSorting.RepairModel

namespace OptimalSorting.Repair
open Model FiniteProgram GeneralizedSorting SampleCount
variable {n : ℕ} {G : Graph n} {α β : Type}

def askLegal (q : Query (graph G)) (next : Bool → FiniteProgram G α) : FiniteProgram G α :=
  if he : (q.tail,q.head) ∈ G.edges then .ask ⟨_,he⟩ next
  else .ask ⟨(q.head,q.tail),q.allowed.resolve_left he⟩ (fun b => next (!b))

def translate : QueryProgram (graph G) α → FiniteProgram G α
  | .ret a => .done a
  | .flip k => .draw 2 (by decide) (fun i => translate (k i))
  | .ask q k => askLegal q (fun a => translate (k a))

theorem askLegal_eval (h : Hidden G) (q : Query (graph G)) (next : Bool → FiniteProgram G α)
    (c : ℝ) (f : α → ℝ) : eval h c f (askLegal q next) =
    c + eval h c f (next (q.answer (hidden h))) := by
  unfold askLegal; split
  next he =>
    by_cases hb : (hidden h).Before q.tail q.head
    · have hv := (before_iff h _ _).mp hb
      change (hidden h).rank q.tail < (hidden h).rank q.head at hb
      simp [eval,Hidden.answer,Query.answer,hb,hv]
    · have hv := mt (before_iff h _ _).mpr hb
      change ¬(hidden h).rank q.tail < (hidden h).rank q.head at hb
      simp [eval,Hidden.answer,Query.answer,hb,hv]
  next he =>
    have hr := (hidden h).rank.injective.ne ((graph G).ne_of_adj q.allowed)
    rcases lt_or_gt_of_ne hr with hb | hb
    · have hv := mt (before_iff h q.head q.tail).mpr hb.asymm
      simp [eval,Hidden.answer,Query.answer,hb,hv]
    · have hv := (before_iff h q.head q.tail).mp hb
      simp [eval,Hidden.answer,Query.answer,hb.asymm,hv]

theorem eval_shift (h : Hidden G) (p : FiniteProgram G α) (c k : ℝ) (f : α → ℝ) :
    eval h c (fun a => k+f a) p = k+eval h c f p := by
  simpa only [zero_add,eval_const] using eval_add h 0 c (fun _ => k) f p

/-- Every finite observation of the library's joint output/query law integrates
to the corresponding evaluation of the translated, physically legal program. -/
theorem translate_costLaw (h : Hidden G) (p : QueryProgram (graph G) α) [Fintype β]
    (obs : α × ℕ → β) (f : β → ℝ) (c : ℝ) (term : α → ℝ)
    (spec : ∀ v ∈ (p.costLaw (fun q => q.answer (hidden h))).support, f (obs v) = c*v.2 + term v.1) :
    finiteExpect ((p.costLaw (fun q => q.answer (hidden h))).map obs) f = eval h c term (translate p) := by
  let oracle := fun q : Query (graph G) => q.answer (hidden h)
  induction p generalizing obs term with
  | ret a =>
    rw [QueryProgram.costLaw,PMF.pure_map,finiteExpect_pure]
    simpa only [Nat.cast_zero,mul_zero,zero_add] using spec (a,0) (by simp [QueryProgram.costLaw])
  | flip k ih =>
    rw [QueryProgram.costLaw,PMF.map_bind,finiteExpect_bind,finiteExpect_uniform]
    change _ = average _
    rw [average,div_eq_inv_mul]
    congr 1; apply Finset.sum_congr rfl
    intro b _
    apply ih b
    intro v hv
    exact spec v ((PMF.mem_support_bind_iff ..).mpr ⟨b,by simp,hv⟩)
  | ask q k ih =>
    rw [translate,askLegal_eval,QueryProgram.costLaw,PMF.map_comp]
    change finiteExpect (((k (oracle q)).costLaw oracle).map (obs ∘ fun v => (v.1,v.2+1))) f = _
    rw [← eval_shift h _ c c term]
    apply ih (oracle q)
    intro v hv
    have hh := spec (v.1,v.2+1) ((PMF.mem_support_map_iff ..).mpr ⟨v,hv,rfl⟩)
    dsimp only [Function.comp_apply]; rw [hh]; push_cast; ring

/-- Transport the bounded repair loop and its exact trace into the Section 8
expectation calculus, including queries used on histories that abort. -/
theorem translate_loop (h : Hidden G) (P : PredictedEdges (graph G)) (trials fuel : ℕ)
    (c : ℝ) (term : Option (RepairState n) → ℝ) :
    eval h c term (translate (repairLoop P trials fuel (repairInitial P))) =
    finiteExpect (repairTraceLaw P (hidden h) trials fuel (some (repairInitial P)))
      (fun z => c*z.2.2.val + term (repairFinish z.1)) := by
  let p := repairLoop P trials fuel (repairInitial P)
  let B := 2*fuel
  let obs := boundedCostValue (α := Option (RepairState n)) B
  let f := fun z : Option (RepairState n) × Fin (B+1) => c*z.2.val+term z.1
  have hb := repairLoop_queries P trials fuel (repairInitial P)
  have hh := translate_costLaw h p obs f c term (fun v hv => by
    have huv := (p.costLaw_bound _ v hv).trans hb
    simp [f,obs,boundedCostValue,min_eq_left huv,B])
  rw [← hh,← repairTrace_cost_law,PMF.map_comp,finiteExpect_map]
  congr 1; funext z
  have hz : z.2.2.val ≤ 2*fuel := Nat.le_of_lt_succ z.2.2.isLt
  simp [obs,f,repairTraceCost,boundedCostValue,B,hz]

end OptimalSorting.Repair
