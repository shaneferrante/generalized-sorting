import OptimalSorting.HighProbabilityTrial
import OptimalSorting.DenseNode

/-! Cap and validate one sparse refinement on its actual surviving edge set. -/
namespace OptimalSorting.HighProbability
open Incidences Model FiniteProgram SampleCount Finset Partial DenseNode PairParameters Phases
variable {n : ℕ} {G : Graph n}

def entries (F : Finset (Edge G)) (pred : Edge G → Bool) (i : Fin (edgeList F).length) :=
  let e := (edgeEnum F i).val
  (e,pred e)

theorem entries_errors (h : Hidden G) (F : Finset (Edge G)) (pred : Edge G → Bool) :
    validationErrors h (entries F pred) = (wrong h pred F).card := by
  let e : Fin (edgeList F).length ↪ Edge G :=
    (edgeEnum F).toEmbedding.trans (Function.Embedding.subtype (· ∈ F))
  have eq : (Mask.badSet h (validationSlots (entries F pred))).map e = wrong h pred F := by
    ext x
    simp only [wrong,mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(edgeEnum F i).property,by simpa [Mask.badSet,Mask.bad,validationSlots,entries,e] using hi⟩
    · rintro ⟨hx,bad⟩
      let i := (edgeEnum F).symm ⟨x,hx⟩
      refine ⟨i,?_,?_⟩
      · simpa [i,Mask.badSet,Mask.bad,validationSlots,entries] using bad
      · simp [e,i]
  rw [← eq,card_map]; rfl

def checkNode (F : Finset (Edge G)) (pred : Edge G → Bool) (t : ℕ) (J : Finset (Edge G)) :=
  validate (entries (F \ J) pred) t

def nodeAttempt (F : Finset (Edge G)) (pred : Edge G → Bool) (cut q M budget volume t : ℕ) :=
  trial (nodeFilter pred cut q M F) budget (fun J => decide (J.card ≤ volume)) (checkNode F pred t)

theorem node_false_accept (h : Hidden G) (F : Finset (Edge G)) (pred : Edge G → Bool)
    (cut q M budget volume t : ℕ) (ht : 0 < t) :
    mean h (nodeAttempt F pred cut q M budget volume t)
      (fun o => o.elim 0 (fun J => if t < (wrong h pred (F \ J)).card then 1 else 0)) ≤ rare n := by
  apply trial_false_accept _ _ _ _ _ _ _ (by unfold rare; positivity)
  intro J _ large
  have v := validation_probability h (entries (F \ J) pred) t ht
  rw [entries_errors] at v
  have small : ¬ 2*(wrong h pred (F \ J)).card < t := by omega
  simpa [checkNode,small,large] using v

private theorem indicator_cost (x cap : ℕ) : (if cap < x then (1:ℝ) else 0) ≤ (x:ℝ)/(cap+1) := by
  by_cases h : cap < x
  · simp only [h,if_true]
    apply (one_le_div (by positivity)).mpr
    exact_mod_cast h
  · simp [h]; positivity

/-- The three contributions to rejection use the actual query, deferral, and bulk
error means of the seeded comparison program for this fixed history. -/
theorem node_rejection (h : Hidden G) (F : Finset (Edge G)) (pred : Edge G → Bool)
    (cut q M budget volume t : ℕ) (ht : 0 < t)
    (hn : 2 ≤ n) (hq : 0 < q) (hqM : q ≤ M) (hcut : 512*M ≤ cut) (hl : seedDraws n M ≤ cut) :
    let W := (wrong h pred F).card
    mean h (nodeAttempt F pred cut q M budget volume t) (fun o => if o.isNone then 1 else 0) ≤
      (20*n+(8+2*sparseMaskConstant:ℝ)*(W/(M:ℝ)))/(budget+1) +
      (F.card/(4*q:ℝ)+(1024*n*q+n*cut+(1+seedDraws n M:ℝ)*W+1))/(volume+1) +
      2*(1+180000*(n:ℝ)*q*Real.log (2+W/((n:ℝ)*q)))/t + rare n := by
  let prog := nodeFilter pred cut q M F
  let err (J : Finset (Edge G)) := (wrong h pred (F \ J)).card
  let accurate := fun J => 2*err J < t
  let keep := fun J : Finset (Edge G) => decide (J.card ≤ volume)
  have complete (J : Finset (Edge G)) (_ : keep J) (a : accurate J) :
      mean h (checkNode F pred t J) (fun b => if b then 0 else 1) ≤ rare n := by
    have v := validation_probability h (entries (F \ J) pred) t ht
    rw [entries_errors] at v
    have small : 2*(wrong h pred (F \ J)).card < t := a
    have large : ¬t < (wrong h pred (F \ J)).card := by omega
    convert v using 2
    funext b; cases b <;> simp [small,large]
  have fail := trial_failure h prog budget keep (checkNode F pred t) accurate (rare n) (by unfold rare; positivity) complete
  have pos : 0 < (t:ℝ) := by positivity
  have point (J : Finset (Edge G)) :
      (if keep J ∧ accurate J then (0:ℝ) else 1) ≤
        (1/((volume:ℝ)+1))*J.card + (2/(t:ℝ))*err J := by
    have vol := indicator_cost J.card volume
    have vpos : 0 ≤ (1/((volume:ℝ)+1))*J.card := by positivity
    have epos : 0 ≤ (2/(t:ℝ))*err J := by positivity
    by_cases good : J.card ≤ volume
    · by_cases a : accurate J
      · simp [keep,good,a]; positivity
      · have hi : t ≤ 2*err J := Nat.le_of_not_gt a
        have hh : 1 ≤ (2:ℝ)*err J / t := (one_le_div pos).mpr (by exact_mod_cast hi)
        simp only [keep,good,decide_true,true_and,a,if_false]; exact le_add_of_nonneg_left vpos |>.trans' (hh.trans_eq (by ring))
    · simp only [keep,good,decide_false,Bool.false_eq_true,false_and,if_false]
      rw [if_pos (Nat.lt_of_not_ge good)] at vol
      linarith [show (1/((volume:ℝ)+1))*J.card = J.card/(volume+1:ℝ) by ring]
  have risk := eval_mono h 0 _ _ point prog
  change mean h prog _ ≤ mean h prog _ at risk
  rw [mean_add,mean_scale,mean_scale] at risk
  obtain ⟨hc,hv,he⟩ := node_bounds h pred F cut q M hn hq hqM hcut hl
  have vol := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1/((volume:ℝ)+1) by positivity)
  have errBound := mul_le_mul_of_nonneg_left he (show 0 ≤ 2/(t:ℝ) by positivity)
  have costBound := div_le_div_of_nonneg_right hc (show 0 ≤ (budget:ℝ)+1 by positivity)
  dsimp only
  change mean h (trial prog budget keep (checkNode F pred t)) _ ≤ _
  apply fail.trans
  change mean h prog (fun J => (J.card:ℝ)) ≤ _ at hv
  change _*(mean h prog (fun J => (J.card:ℝ))) ≤ _ at vol
  change _*(mean h prog (fun J => (err J:ℝ))) ≤ _ at errBound
  change cost h prog / _ ≤ _ at costBound
  exact (add_le_add_right (add_le_add costBound (risk.trans (add_le_add vol errBound))) _).trans_eq (by ring)

end OptimalSorting.HighProbability
