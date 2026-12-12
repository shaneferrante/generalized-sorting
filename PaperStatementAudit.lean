import OptimalSorting
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.List.ChainOfFn
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure

/-! Compare the exported sorter with Theorem 1 of *Optimal Generalized Sorting*.
Run `lake env lean PaperStatementAudit.lean` from the formal directory.

The public graph is any mathlib simple graph. A permutation specifies the
unknown answer and its comparison oracle. The last theorem bounds the
integral of the actual machine query count under the infinite fair-bit law. -/
namespace StatementAudit
open OptimalSorting OptimalSorting.Model
open OptimalSorting.SorterMachine
open GeneralizedSorting

/-- List every public edge once, using increasing vertex labels as its stored endpoints. -/
noncomputable def encode {n : ℕ} (H : SimpleGraph (Fin n)) : Model.Graph n := by
  classical
  let E := Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)
  exact ⟨E.toList, E.nodup_toList, fun e h => (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2.1⟩

theorem encoded_adj {n : ℕ} (H : SimpleGraph (Fin n)) (u v : Fin n) :
    (encode H).Adj u v ↔ H.Adj u v := by
  classical
  simp only [Model.Graph.Adj, encode, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h|h)
    · exact h.2
    · exact h.2.symm
  · intro h
    rcases lt_trichotomy u v with hlt|rfl|hgt
    · exact Or.inl ⟨hlt,h⟩
    · exact (H.loopless _ h).elim
    · exact Or.inr ⟨hgt,h.symm⟩

/-- Consecutive positions in the hidden order must be joined by an edge. -/
abbrev Promise {n : ℕ} (H : SimpleGraph (Fin n)) (p : Equiv.Perm (Fin n)) :=
  ∀ (i : ℕ) (hi : i + 1 < n), H.Adj (p ⟨i,by omega⟩) (p ⟨i+1,hi⟩)

noncomputable def hiddenInput {n : ℕ} (H : SimpleGraph (Fin n)) (p : Equiv.Perm (Fin n))
    (path : Promise H p) : Hidden (encode H) where
  order := List.ofFn p
  rank := fun v => (p.symm v).val
  complete := by
    ext x
    simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_univ, iff_true]
    exact p.surjective x
  increasing := List.pairwise_ofFn.mpr (by intro i j hij; simpa using hij)
  path := List.isChain_ofFn.mpr (fun i hi => (encoded_adj ..).mpr (path i hi))

/-- Each physical query returns exactly the comparison of the two positions in the permutation. -/
theorem oracle_answer {n} (H : SimpleGraph (Fin n)) (p : Equiv.Perm (Fin n)) (hp : Promise H p)
    (e : Query (Repair.graph (encode H))) :
    e.answer (Repair.hidden (hiddenInput H p hp)) = decide (p.symm e.tail < p.symm e.head) := by
  unfold Query.answer
  exact decide_eq_decide.mpr (Repair.before_iff (hiddenInput H p hp) e.tail e.head)

-- On zero or one vertex the physical device cannot charge a query, for any fuel.
theorem no_queries_small {n R w : ℕ} (G : Model.Graph n) (hn : n < 2)
    (p : QueryRAM.WordProgram R w) (oracle : Query (Repair.graph G) → Bool) (tape : ℕ → Fin 2)
    (fuel : ℕ) (s : QueryRAM.WordConfig R w) :
    (QueryRAM.wordRun (Repair.graph G) p oracle tape fuel s).queries = s.queries := by
  have noEdge (q : Query (Repair.graph G)) : False := by
    have less {u v : Fin n} (he : (u,v) ∈ G.edges) : False := by
      have hlt := G.canonical _ he
      have := u.isLt
      have := v.isLt
      change u.val < v.val at hlt
      omega
    rcases q.allowed with h|h <;> exact less h
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    unfold QueryRAM.wordRun
    split
    · rfl
    · rename_i t ht
      rw [ih]
      unfold QueryRAM.wordStep at ht
      split at ht
      · contradiction
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ht
        rfl
      · cases ht; rfl
      · obtain ⟨query, _, _⟩ := Option.map_eq_some_iff.mp ht
        exact (noEdge query).elim

-- State the paper's guarantees using only a standard simple graph, an arbitrary
-- permutation of its vertices, and adjacency of consecutive vertices.
theorem from_paper_promise :
    ∃ fuel time coins : Polynomial ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (p : Equiv.Perm (Fin n)) (hp : Promise H p),
    (∀ bits, let r := wordRun (hiddenInput H p hp) (fuel.eval n) bits 0
      r.value.pc.val = code.codeSize ∧ output n r.value.state = vertices (List.ofFn p) ∧
      bitTime (encode H) (fuel.eval n) ≤ time.eval n) ∧
    (∀ m ≥ coins.eval n, SampleCount.average (fun w : SampleCount.Tape m Bool =>
      ((wordRun (hiddenInput H p hp) (fuel.eval n) (FairCompiler.tape w) 0).queries : ℝ)) ≤ C * n * Real.log n) := by
  obtain ⟨f,t,b,law⟩ := theorem_one
  refine ⟨f,t,b,((idealQueryFactor+1:ℕ)*(3/Real.log 2)),by positivity,?_⟩
  intro n H p hp
  obtain ⟨always,mean⟩ := law n (encode H) (hiddenInput H p hp)
  refine ⟨fun bits => ⟨(always bits 0).1,(always bits 0).2.1,(always bits 0).2.2.2⟩,?_⟩
  intro m hm
  by_cases hn : 2 ≤ n
  · exact mean hn m hm
  · have eq (w : SampleCount.Tape m Bool) :
        (wordRun (hiddenInput H p hp) (f.eval n) (FairCompiler.tape w) 0).queries = 0 :=
      no_queries_small (encode H) (by omega) _ _ _ _ _
    simp only [eq,Nat.cast_zero,SampleCount.average]
    rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> simp

open MeasureTheory
open scoped ENNReal

/-- The usual infinite sequence of independent, unbiased coin flips. -/
noncomputable def fairBits : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)

def tapePrefix (m : ℕ) (bits : ℕ → Bool) : Fin m → Bool := fun i => bits i

theorem measurable_prefix (m : ℕ) : Measurable (tapePrefix m) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val)

private theorem prefix_weight (m : ℕ) (w : Fin m → Bool) :
    (fairBits.map (tapePrefix m)).real {w} = ((2:ℝ)^m)⁻¹ := by
  classical
  rw [measureReal_def,Measure.map_apply (measurable_prefix m) (measurableSet_singleton w)]
  let box := fun i : ℕ => ({FairCompiler.tape w i} : Set Bool)
  have event : tapePrefix m ⁻¹' {w} = (↑(Finset.range m) : Set ℕ).pi box := by
    ext bits
    change tapePrefix m bits = w ↔ ∀ i ∈ Finset.range m, bits i ∈ box i
    constructor
    · intro h i hi
      have lt := Finset.mem_range.mp hi
      simpa [box,FairCompiler.tape,lt,tapePrefix] using congrFun h ⟨i,lt⟩
    · intro h
      funext i
      simpa [box,FairCompiler.tape,i.isLt,tapePrefix] using h i.val (Finset.mem_range.mpr i.isLt)
  rw [event,fairBits,Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  have half (i : ℕ) : (PMF.uniformOfFintype Bool).toMeasure (box i) = (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
    simp
  change (∏ i ∈ Finset.range m, (PMF.uniformOfFintype Bool).toMeasure (box i)).toReal = _
  rw [Finset.prod_congr rfl (fun i _ => half i)]
  simp

private theorem fair_prefix_mean (m : ℕ) (f : (Fin m → Bool) → ℝ) :
    Integrable (fun bits => f (tapePrefix m bits)) fairBits ∧
    (∫ bits, f (tapePrefix m bits) ∂fairBits) = SampleCount.average f := by
  haveI : IsProbabilityMeasure fairBits := by unfold fairBits; infer_instance
  haveI := Measure.isProbabilityMeasure_map (μ := fairBits) (measurable_prefix m).aemeasurable
  have hf : Integrable f (fairBits.map (tapePrefix m)) := .of_finite
  refine ⟨hf.comp_measurable (measurable_prefix m),?_⟩
  rw [← integral_map (measurable_prefix m).aemeasurable hf.aestronglyMeasurable,integral_fintype _ hf]
  simp only [prefix_weight,smul_eq_mul,← Finset.mul_sum,SampleCount.average,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,div_eq_inv_mul]

private theorem step_bit_bound {n R w : ℕ} (G : Model.Graph n) (p : QueryRAM.WordProgram R w)
    (oracle : Query (Repair.graph G) → Bool) (bits : ℕ → Fin 2) (s t : QueryRAM.WordConfig R w)
    (step : QueryRAM.wordStep (Repair.graph G) p oracle bits s = some t) : t.nextBit ≤ s.nextBit + 1 := by
  unfold QueryRAM.wordStep at step
  split at step
  · contradiction
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp step
    exact Nat.le_succ _
  · cases step; rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp step
    exact Nat.le_succ _

private theorem run_agrees {n R w : ℕ} (G : Model.Graph n) (p : QueryRAM.WordProgram R w)
    (oracle : Query (Repair.graph G) → Bool) (a b : ℕ → Fin 2) (fuel : ℕ)
    (s : QueryRAM.WordConfig R w) (same : ∀ i < s.nextBit + fuel, a i = b i) :
    QueryRAM.wordRun (Repair.graph G) p oracle a fuel s = QueryRAM.wordRun (Repair.graph G) p oracle b fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    have first := same s.nextBit (by omega)
    have agree : QueryRAM.wordStep (Repair.graph G) p oracle a s = QueryRAM.wordStep (Repair.graph G) p oracle b s := by
      unfold QueryRAM.wordStep
      split <;> simp_all
    rw [QueryRAM.wordRun,QueryRAM.wordRun,← agree]
    cases hstep : QueryRAM.wordStep (Repair.graph G) p oracle a s with
    | none => rfl
    | some t =>
      have bound := step_bit_bound G p oracle a s t hstep
      exact ih t (fun i hi => same i (by omega))

/-- Theorem 1 with expectation over mathlib's infinite fair product measure.
Integrability is part of the conclusion. -/
theorem theorem_one_iid :
    ∃ fuel time : Polynomial ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (p : Equiv.Perm (Fin n)) (hp : Promise H p),
    let run := fun bits => wordRun (hiddenInput H p hp) (fuel.eval n) bits 0
    let queries := fun bits => ((run bits).queries : ℝ)
    (∀ bits, (run bits).value.pc.val = code.codeSize ∧
      output n (run bits).value.state = vertices (List.ofFn p) ∧
      bitTime (encode H) (fuel.eval n) ≤ time.eval n) ∧
    Integrable queries fairBits ∧ (∫ bits, queries bits ∂fairBits) ≤ C * n * Real.log n := by
  obtain ⟨fuel,time,coins,C,pos,law⟩ := from_paper_promise
  refine ⟨fuel,time,C,pos,?_⟩
  intro n H p hp
  obtain ⟨always,mean⟩ := law n H p hp
  let m := max (coins.eval n) (8 * fuel.eval n)
  let cost := fun bits => ((wordRun (hiddenInput H p hp) (fuel.eval n) bits 0).queries : ℝ)
  let f := fun w : Fin m → Bool => cost (FairCompiler.tape w)
  have hm : 8 * fuel.eval n ≤ m := le_max_right ..
  have eq : cost = fun bits => f (tapePrefix m bits) := by
    funext bits
    apply congrArg (fun (r : QueryRun _) => (r.queries : ℝ))
    apply run_agrees
    intro i hi
    change i < 0 + 8 * fuel.eval n at hi
    have ilt : i < m := by omega
    simp [SamplerWork.coinTape,FairCompiler.tape,tapePrefix,ilt]
  obtain ⟨integrable,expect⟩ := fair_prefix_mean m f
  refine ⟨always,?_,?_⟩
  · change Integrable cost fairBits
    rw [eq]; exact integrable
  · change (∫ bits, cost bits ∂fairBits) ≤ _
    rw [eq,expect]
    exact mean m (le_max_left ..)

private theorem program_prefix {n α} {G : Model.Graph n} (h : Hidden G) (p : Program G α)
    (a b : ℕ → Bool) (i : ℕ)
    (same : ∀ j < i+FairCompiler.bitDepth p, a j = b j) :
    Model.run h a p i = Model.run h b p i := by
  induction p generalizing i with
  | done => rfl
  | ask e k ih =>
    simp only [Model.run]
    rw [ih (h.answer e) i (fun j hj => same j (hj.trans_le
      (Nat.add_le_add_left (FairCompiler.branch_depth k _) _)))]
  | coin k ih =>
    change ∀ j < i+(1+max _ _), _ at same
    have first := same i (by omega)
    simp only [Model.run,first]
    rw [ih (b i) (i+1) (fun j hj => same j (by have := FairCompiler.branch_depth k (b i); omega))]

/-- The physical query tail on the paper's graph and permutation, under IID fair bits. -/
theorem high_probability_queries_iid :
    (∀ (n : ℕ) (H : SimpleGraph (Fin n)) (p : Equiv.Perm (Fin n)) (hp : Promise H p)
      (bits : ℕ → Bool), (Model.run (hiddenInput H p hp) bits (HighProbability.sorter (encode H)) 0).value =
        List.ofFn p) ∧
    ∀ c : ℝ, 0 < c → ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n))
      (p : Equiv.Perm (Fin n)) (hp : Promise H p), 2 ≤ n →
        fairBits.real {bits | K*n*Real.log n <
          ((Model.run (hiddenInput H p hp) bits (HighProbability.sorter (encode H)) 0).queries : ℝ)} ≤
          (n:ℝ)^(-c) := by
  refine ⟨fun n H p hp bits => HighProbability.sorter_exact (hiddenInput H p hp) bits 0,?_⟩
  intro c hc
  obtain ⟨C,law⟩ := HighProbability.high_probability_queries.2 c hc
  refine ⟨(C+1:ℝ)*(3/Real.log 2),by positivity,?_⟩
  intro n H p hp hn
  let prog := HighProbability.sorter (encode H)
  let h := hiddenInput H p hp
  let m := FairCompiler.bitDepth prog
  let q := fun bits => (Model.run h bits prog 0).queries
  let event : Set (Fin m → Bool) := {w | C*n*Phases.L n < q (FairCompiler.tape w)}
  have agree (bits : ℕ → Bool) : q bits = q (FairCompiler.tape (tapePrefix m bits)) := by
    apply congrArg (fun (r : Model.Run _) => r.queries)
    apply program_prefix
    intro j hj
    have lt : j<m := by simpa [m] using hj
    simp [FairCompiler.tape,tapePrefix,lt]
  have scale : ((C*n*Phases.L n:ℕ):ℝ) ≤ ((C+1:ℝ)*(3/Real.log 2))*n*Real.log n := by
    push_cast
    calc
      _ ≤ (C+1:ℝ)*n*((3/Real.log 2)*Real.log n) := by
        gcongr <;> first | linarith | exact logarithmic_scale hn
      _ = _ := by ring
  have sub : {bits | ((C+1:ℝ)*(3/Real.log 2))*n*Real.log n < (q bits:ℝ)} ⊆
      (tapePrefix m) ⁻¹' event := by
    intro bits exceeds
    change C*n*Phases.L n < q (FairCompiler.tape (tapePrefix m bits))
    rw [← agree]
    exact_mod_cast scale.trans_lt exceeds
  have measurable : MeasurableSet event := Set.Finite.measurableSet (Set.toFinite _)
  let f := event.indicator (fun _ => (1:ℝ))
  have integral := (fair_prefix_mean m f).2
  have idf : (fun bits => f (tapePrefix m bits)) =
      ((tapePrefix m) ⁻¹' event).indicator (fun _ => (1:ℝ)) := by rfl
  rw [idf] at integral
  have prob : fairBits.real ((tapePrefix m) ⁻¹' event) = SampleCount.average f :=
    (integral_indicator_one (μ := fairBits) (measurable_prefix m measurable)).symm.trans integral
  haveI : IsProbabilityMeasure fairBits := by unfold fairBits; infer_instance
  apply (measureReal_mono sub).trans
  rw [prob]
  have equiv : f = fun w : Fin m → Bool => if C*n*Phases.L n < q (FairCompiler.tape w) then 1 else 0 := by
    funext w; simp [f,event,Set.indicator_apply]
  rw [equiv]
  exact law n (encode H) h hn m le_rfl

/-- The stronger fair-bit sorter retains the expectation bound on the same
paper inputs, including graphs with zero or one vertex. -/
theorem high_probability_mean_iid : ∃ K : ℝ, 0<K ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n))
    (p : Equiv.Perm (Fin n)) (hp : Promise H p),
    let queries := fun bits => ((Model.run (hiddenInput H p hp) bits (HighProbability.sorter (encode H)) 0).queries : ℝ)
    Integrable queries fairBits ∧ (∫ bits, queries bits ∂fairBits) ≤ K*n*Real.log n := by
  obtain ⟨C,mean⟩ := HighProbability.expected_queries
  refine ⟨(C+1:ℝ)*(3/Real.log 2),by positivity,?_⟩
  intro n H p hp queries
  let prog := HighProbability.sorter (encode H)
  let m := FairCompiler.bitDepth prog
  let f := fun w : Fin m → Bool => queries (FairCompiler.tape w)
  have agree : queries=fun bits => f (tapePrefix m bits) := by
    funext bits
    apply congrArg (fun r : Model.Run _ => (r.queries:ℝ))
    apply program_prefix
    intro j hj
    have lt : j<m := by simpa [m] using hj
    simp [FairCompiler.tape,tapePrefix,lt]
  obtain ⟨integrable,expected⟩ := fair_prefix_mean m f
  rw [agree,expected]
  refine ⟨integrable,?_⟩
  by_cases hn : 2≤n
  · apply (mean n (encode H) (hiddenInput H p hp) hn m le_rfl).trans
    push_cast
    calc
      _ ≤ (C+1:ℝ)*n*((3/Real.log 2)*Real.log n) := by
        gcongr <;> first | linarith | exact logarithmic_scale hn
      _ = _ := by ring
  · have noEdges : (encode H).edges=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      have he' := (encode H).canonical e he
      have hl := e.1.isLt
      have hr := e.2.isLt
      change e.1.val<e.2.val at he'
      omega
    have small : ¬HighProbability.largeInput n := fun h => hn h.1
    have zero : f=fun _ => 0 := by
      funext w; simp [f,queries,HighProbability.sorter,small,Model.fallback_exact,noEdges]
    rw [zero,OptimalSorting.average_const]
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;> simp

#print axioms high_probability_mean_iid
#print axioms high_probability_queries_iid
#print axioms OptimalSorting.SorterMachine.theorem_one
#print axioms oracle_answer
#print axioms theorem_one_iid

end StatementAudit
