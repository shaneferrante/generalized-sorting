import OptimalSorting.PartialPredictorRAM

namespace OptimalSorting.OrdinaryPredictorMachine
open Model Incidences Finset FiniteProgram SampleCount CallTrace
variable {n : ℕ} {G : Graph n}

theorem stage_cap (a : Incidences.Array G) (hw : 0<a.width) (hn : 0<n) (hm : a.edges.length≤n^2)
    (hD : a.width≤n) (cap i : ℕ) (h : Hidden G) (tape : ℕ → Fin 2) (j : ℕ) :
    (OrdinarySequenceMachine.result a hw hn cap i h tape j).cap≤cap+j*((3*n^2+2)*DrawWork.sampleLimit n) := by
  induction j with
  | zero => simp [OrdinarySequenceMachine.result,CallTrace.pure]
  | succ j ih =>
    let v := OrdinarySequenceMachine.result a hw hn cap i h tape j
    let b := (3*n^2+2)*DrawWork.sampleLimit n
    change (v.bind (OrdinarySequenceMachine.next j a hw hn v.cap v.next h tape)).cap≤cap+(j+1)*b
    have old : v.cap≤cap+j*b := ih
    rw [Nat.succ_mul j]
    cases hx : v.value with
    | none => simp only [Result.bind,hx]; omega
    | some x =>
      cases x with
      | none => simp only [Result.bind,hx,OrdinarySequenceMachine.next,CallTrace.pure]; omega
      | some U =>
        have hc := StageCallMachine.ordinary_cap (OrdinarySequenceMachine.index j) a U.val U.property hw
          (OrdinarySequenceMachine.pad a hw hn) v.cap v.next h tape hm hD
        simp only [Result.bind,hx,OrdinarySequenceMachine.next,Result.map]
        exact hc.trans (by dsimp only [b] at *; omega)

def growth (n : ℕ) := CoarseCountMachine.count n+3*((3*n^2+2)*DrawWork.sampleLimit n)

theorem cap_bound (F : Finset (Edge G)) (h : Hidden G) (bits : ℕ → Bool) (cap i : ℕ) :
    (result F h bits cap i).cap≤cap+growth n := by
  by_cases hF : F.Nonempty
  · let tape := SamplerWork.coinTape bits
    let v := SampledCoarseMachine.trace F h tape cap i
    have cv : v.cap≤cap+CoarseCountMachine.count n := VectorDraw.cap_bound .. 
    simp only [result,dif_pos hF,activeResult]
    change (v.bind _).cap≤_
    cases hx : v.value with
    | none => simp only [Result.bind,hx]; unfold growth; omega
    | some xs =>
      let D := F.card ⌈/⌉ n
      let a := predictArray F (orderPredict xs) D
      have len : a.edges.length=F.card := edgeList_length F
      have hh := stage_cap a (positive F hF).2 (positive F hF).1 (len ▸ Partial.edge_count F)
        (Partial.density_bounds F (positive F hF).1).2.1 v.cap v.next h tape 3
      simp only [Result.bind,hx,tail,Result.map]
      exact hh.trans (by unfold growth; omega)
  · simp [result,hF,CallTrace.pure]

theorem output_spec (F : Finset (Edge G)) (h : Hidden G) (bits : ℕ → Bool) (cap i : ℕ) (x : Output G)
    (hx : (result F h bits cap i).value=some x) :
    x.1⊆F ∧ (F.Nonempty → x.2.toFinset=univ ∧ x.2.Nodup) := by
  by_cases hF : F.Nonempty
  · let tape := SamplerWork.coinTape bits
    let v := SampledCoarseMachine.trace F h tape cap i
    simp only [result,dif_pos hF,activeResult] at hx
    change (v.bind _).value=some x at hx
    cases hv : v.value with
    | none => simp [Result.bind,hv] at hx
    | some xs =>
      have coarse : ((VectorDraw.choices (edgeList F).length tape (CoarseCountMachine.count n) cap i).value.map
          (SampledCoarseMachine.ordering F h))=some xs := hv
      obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp coarse
      simp only [Result.bind,hv,tail,Result.map] at hx
      obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp hx
      have he := Coarse.topSort_extension _ h.rank (trueArcs_valid h (SampledCoarseMachine.training F w)) n univ (by simp)
      exact ⟨Partial.finish_subset F _ _ z,fun _ => ⟨he.1,he.2.1⟩⟩
  · simp only [result,dif_neg hF,CallTrace.pure,Option.some.injEq] at hx
    subst x; exact ⟨Subset.refl _,fun contra => (hF contra).elim⟩

end OptimalSorting.OrdinaryPredictorMachine
