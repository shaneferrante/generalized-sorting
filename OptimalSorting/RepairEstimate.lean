import OptimalSorting.RepairProgram

namespace OptimalSorting.Repair
open Finset Model FiniteProgram GeneralizedSorting Phases
variable {n : ℕ} {G : Graph n}

def loop (pred : Edge G → Bool) :=
  let P := prediction pred
  translate (repairLoop P (repairTrials n 6) (repairFuel n) (repairInitial P))

def finish (G : Graph n) (state : Option (RepairState n)) : FiniteProgram G (List (Vertex n)) :=
  match state.bind repairOutput with
  | some rank => .done (toList rank)
  | none => ofFixed (fun _ => false) (fallback G) 0

def recover (pred : Edge G → Bool) := (loop pred).bind (finish G)

theorem finish_fallback (h : Hidden G) (state : Option (RepairState n))
    (hf : state.bind repairOutput = none) (c : ℝ) (f : List (Vertex n) → ℝ) :
    eval h c f (finish G state) = c*G.edges.length + f h.order := by
  simp only [finish,hf,eval_fixed,fallback_exact]

theorem recover_estimate (h : Hidden G) (pred : Edge G → Bool) (hn : 2 ≤ n) :
    cost h (recover pred) ≤ 2*Schedule.errorCount h (allEdges G) pred + 32*(n:ℝ)*L n ∧
    mean h (recover pred) (fun out => if out = h.order then (0:ℝ) else 1) = 0 := by
  classical
  let H := hidden h
  let P := prediction pred
  let trials := repairTrials n 6
  let fuel := repairFuel n
  let T := repairRecordThreshold n 6
  let W := (arcErrors H P.arcs).card
  let tr := repairTraceLaw P H trials fuel (some (repairInitial P))
  let dead : Finset (RepairTraceValue n fuel) := univ.filter (fun z => repairFinish z.1 = none)
  let high : Finset (RepairTraceValue n fuel) := univ.filter (fun z => z.1.isSome ∧ ∃ u, T ≤ (z.2.1 u).val)
  let bad := dead ∪ high
  let cap := 2*(W+n)+2*n*T
  let extra := 3*(n+1)^3
  let oracle := fun q : Query (graph G) => q.answer H
  let p := repairLoop P trials fuel (repairInitial P)
  have hcover := prediction_covers pred
  have hdead : eventProbability tr dead ≤ (((n+1:ℕ):ℝ)^6)⁻¹ := by
    have he : eventProbability tr dead = ((p.law oracle) none).toReal := by
      rw [pmf_point_expectation,← repairTrace_finish_law,finiteExpect_map]
      simp only [eventProbability,dead,mem_filter,mem_univ,true_and,tr]
    exact he.trans_le (repair_uncapped_failure P H 6 hcover)
  have hhigh := (repairTrace_union_tail P H trials fuel 6 hcover).trans (repair_union_scale n 6)
  have hbad : eventProbability tr bad ≤ 2*(((n+1:ℕ):ℝ)^6)⁻¹ :=
    (eventProbability_union_le tr dead high).trans (by change eventProbability tr dead+eventProbability tr high ≤ _; change eventProbability tr high ≤ _ at hhigh; linarith)
  have hfinish (z : RepairTraceValue n fuel) (hz : z ∈ tr.support) {s : RepairState n}
      (hs : repairFinish z.1 = some s) : repairOutput s = some H.rank := by
    have hm : some s ∈ (p.law oracle).support := by
      rw [← repairTrace_finish_law]; exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,hs⟩
    obtain ⟨hi,hfull⟩ := repairLoop_support P H trials fuel (repairInitial P) (repairInitial_invariant ..) s hm
    exact repairOutput_correct P H s hi hcover hfull
  have hlen : G.edges.length ≤ n^2 := by
    have he : (allEdges G).card = G.edges.length := by
      rw [allEdges,List.toFinset_card_of_nodup G.nodup.attach,List.length_attach]
    rw [← he]; exact Partial.edge_count _
  have hfc (z : RepairTraceValue n fuel) (hz : z ∈ tr.support) :
      cost h (finish G (repairFinish z.1)) ≤ n^2 := by
    cases hh : repairFinish z.1 with
    | none =>
      change eval h 1 _ _ ≤ _
      rw [finish_fallback h none rfl]; simpa using (show (G.edges.length:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hlen)
    | some s =>
      rw [cost,finish,Option.bind_some,hfinish z hz hh]; change (0:ℝ) ≤ _; positivity
  have htrace (z : RepairTraceValue n fuel) (hz : z ∈ tr.support) :
      1*(z.2.2.val:ℝ)+cost h (finish G (repairFinish z.1)) ≤ (cap:ℝ)+(extra:ℝ)*(if z ∈ bad then 1 else 0) := by
    have hq : z.2.2.val ≤ 2*fuel := Nat.le_of_lt_succ z.2.2.isLt
    by_cases hb : z ∈ bad
    · simp only [hb,if_true,mul_one,one_mul]
      have hu : 2*fuel+n^2 ≤ extra := by dsimp [extra,fuel,repairFuel]; nlinarith
      have hq' : (z.2.2.val:ℝ)+(n:ℝ)^2 ≤ extra := by exact_mod_cast (Nat.add_le_add_right hq (n^2)).trans hu
      linarith [hfc z hz,Nat.cast_nonneg (α := ℝ) cap]
    · simp only [hb,if_false,mul_zero,add_zero,one_mul]
      have hnd : repairFinish z.1 ≠ none := by
        intro hh; exact hb (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
      obtain ⟨s,hout⟩ := Option.ne_none_iff_exists'.mp hnd
      have hzsome : z.1.isSome := by cases ha : z.1 <;> simp_all [repairFinish]
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hzsome
      have hmarks (u : Fin n) : (z.2.1 u).val ≤ T := by
        by_contra! ht; exact hb (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hzsome,u,ht.le⟩))
      have hm : repairTraceMarks z ≤ n*T := by simpa [repairTraceMarks] using sum_le_sum (s := (univ : Finset (Fin n))) (fun u _ => hmarks u)
      have hbase := repairTrace_queries P H trials fuel hcover z hz v hv
      have hbudget : z.2.2.val ≤ cap := by
        simpa only [cap,W,Nat.mul_assoc] using hbase.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hm) _)
      rw [hout,cost,finish,Option.bind_some,hfinish z hz hout]; change _+0 ≤ (cap:ℝ)
      simpa using (show (z.2.2.val:ℝ) ≤ cap by exact_mod_cast hbudget)
  constructor
  · change eval h 1 (fun _ => 0) ((translate p).bind (finish G)) ≤ _
    rw [eval_bind,translate_loop]
    apply (finiteExpect_mono_support tr htrace).trans
    rw [finiteExpect_add,finiteExpect_const,finiteExpect_mul_const]
    change (cap:ℝ)+(extra:ℝ)*eventProbability tr bad ≤ _
    have hscaled := mul_le_mul_of_nonneg_left hbad (by positivity : 0 ≤ (extra:ℝ))
    have hsmall : (extra:ℝ)*(2*(((n+1:ℕ):ℝ)^6)⁻¹) ≤ 6 := by
      dsimp [extra]; push_cast
      rw [show (6:ℕ) = 3+3 by decide,pow_add,mul_inv_rev]
      have hp : (0:ℝ) < (n+1:ℝ)^3 := by positivity
      field_simp; nlinarith [one_le_pow₀ (n := 3) (show (1:ℝ) ≤ n+1 by linarith [Nat.cast_nonneg (α := ℝ) n])]
    have hT : T ≤ 12*L n := Nat.mul_le_mul_left 12 (Nat.clog_mono_right 2 (by omega : n+1 ≤ n+2))
    have hL := two_le_L hn
    have hnl : 2*n ≤ n*L n := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left n hL
    have hnL : (2:ℝ)*n ≤ n*L n := by exact_mod_cast hnl
    have hmin : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hT' : (n:ℝ)*T ≤ n*(12*L n) := by exact_mod_cast Nat.mul_le_mul_left n hT
    dsimp only [cap,W]; rw [prediction_error]; push_cast
    linarith only [hscaled,hsmall,hnL,hT',hmin]
  · change eval h 0 _ ((translate p).bind (finish G)) = 0
    rw [eval_bind,translate_loop]
    let f := fun out : List (Vertex n) => if out = h.order then (0:ℝ) else 1
    have hzero (z : RepairTraceValue n fuel) (hz : z ∈ tr.support) :
        0*(z.2.2.val:ℝ)+eval h 0 f (finish G (repairFinish z.1)) = 0 := by
      simp only [zero_mul,zero_add]
      cases hh : repairFinish z.1 with
      | none => rw [finish_fallback h none rfl]; simp [f]
      | some s =>
        rw [finish,Option.bind_some,hfinish z hz hh]
        simp [eval,f,H,toList_exact]
    exact le_antisymm ((finiteExpect_mono_support tr (fun z hz => (hzero z hz).le)).trans_eq (finiteExpect_const ..))
      ((finiteExpect_const tr 0).symm.le.trans (finiteExpect_mono_support tr (fun z hz => (hzero z hz).ge)))

end OptimalSorting.Repair
