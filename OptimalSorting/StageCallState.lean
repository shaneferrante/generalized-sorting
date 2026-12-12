import OptimalSorting.StageCallMachine

namespace OptimalSorting.StageCallMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine PairDrawMachine PairSampling SamplerPairMachine FirstWitnessMachine StageParametersMachine
variable {n : ℕ} {G : Graph n}

namespace WithParameters

theorem preserves_public (seed : Bool) (rates : Parameters seed) (v : Fin 73) (hv : 64≤v.val) : v∉(code seed rates).writes := by
  have arithmetic : v∉((ParameterProgram.code rates.instructions).rename (low (by decide))).writes := by
    rw [Code.rename_writes]; rintro hm; obtain ⟨k,_,rfl⟩ := mem_image.mp hm
    have hk := k.isLt; change 64≤k.val at hv; omega
  have pair : v∉((ScreenedPairMachine.code seed).rename (low (by decide))).writes := by
    rw [Block.rename_writes]; rintro hm; obtain ⟨k,_,rfl⟩ := mem_image.mp hm
    exact (Nat.not_le_of_gt k.isLt) hv
  have ops : ∀ v : Fin 73, 64≤v.val → v∉(opsCode load).writes ∧ v∉(opsCode install).writes := by decide
  simp only [code,prepare,Block.writes,RandomRAM.Block.writes,Code.writes,mem_union,not_or]
  exact ⟨⟨(ops v hv).1,arithmetic,(ops v hv).2⟩,pair⟩

theorem result_subset (seed : Bool) (rates : Parameters seed) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots)
    (hd : 0<a.width) (hp : (padding n a.width).Nonempty) (q M cap i : ℕ) (h : Hidden G) (tape : ℕ → Fin 2)
    (U : Finset ℕ) (hU : (result seed rates a A ha hd hp q M cap i h tape).value=some (some U)) : U⊆A := by
  obtain ⟨w,_,hw⟩ := Option.map_eq_some_iff.mp hU
  let t := rowThreshold seed a.width q
  let th := maskThreshold seed a.width M
  let k := maskDraws n a.width th
  let l := screenDraws seed n M
  let N := rates.witnesses n a.width
  let K := (2*n) ⌈/⌉ (t+1)
  let R := (screen a A ha hd t k l N h seed w).value
  have hR := screen_sub a A ha hd t k l N h seed w
  let hr : R⊆a.allSlots := hR.trans ha
  change (PairedPassMachine.outcome a A R hr hd (2*t) th K w h).value=some U at hw
  dsimp only [PairedPassMachine.outcome] at hw
  split at hw
  · contradiction
  · rename_i x hx
    exact (MaskedPassMachine.subset _ _ _ _ _ _ _ _ _ _ _ _ _ hw).trans ((a.remainder_subset R false (2*t) x).trans hR)

end WithParameters

theorem preserves_public (seed : Bool) (j : Fin 3) (v : Fin 73) (hv : 64≤v.val) : v∉(code seed j).writes :=
  WithParameters.preserves_public seed (stageParameters seed j) v hv

theorem result_subset (seed : Bool) (j : Fin 3) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots)
    (hd : 0<a.width) (hp : (padding n a.width).Nonempty) (q M cap i : ℕ) (h : Hidden G) (tape : ℕ → Fin 2)
    (U : Finset ℕ) (hU : (result seed j a A ha hd hp q M cap i h tape).value=some (some U)) : U⊆A :=
  WithParameters.result_subset seed (stageParameters seed j) a A ha hd hp q M cap i h tape U hU

private theorem ordinary_draw_count (a : Incidences.Array G) (A : Finset ℕ) (hd : 0<a.width) (hp : (padding n a.width).Nonempty)
    (k l N : ℕ) : (ordinary a A hd hp k l N).draws=a.edges.length*l+(a.edges.length*k+N+(a.edges.length*k+N)) := rfl

theorem count_upper (n m k l N cap cap' u : ℕ) (hm : m≤n^2) (hk : k≤u) (hl : l≤u) (hN : N≤u)
    (hc : cap'≤cap+(m*l+(m*k+N+(m*k+N)))) : cap'≤cap+(3*n^2+2)*u := by
  have hmk := Nat.mul_le_mul hm hk
  have hml := Nat.mul_le_mul hm hl
  rw [Nat.add_mul,Nat.mul_assoc]; omega

private theorem draw_cap (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N cap i : ℕ) (tape : ℕ → Fin 2) :
    ((ordinary a A hd hp k l N).path tape cap i).cap ≤ cap+(a.edges.length*l+(a.edges.length*k+N+(a.edges.length*k+N))) := by
  let args : Store 49 := fun j => match j.val with
    | 38 => SplitMachine.table a true | 39 => SplitMachine.table a false | 40 => liveMask a A
    | 41 => Data.unary a.width | 42 => Data.unary k | 43 => Data.unary l | 44 => Data.unary N
    | 45 => Data.unary n | _ => .nil
  have hin : Args a A k l N args := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hc := (ordinary_checked a A ha hd hp k l N args hin).cap tape cap i
  rwa [ordinary_draw_count] at hc

theorem ordinary_trace_cap (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots)
    (hd : 0<a.width) (hp : (padding n a.width).Nonempty) (k l N t th K cap i : ℕ) (h : Hidden G) (tape : ℕ → Fin 2)
    (hm : a.edges.length≤n^2) (hk : k≤DrawWork.sampleLimit n) (hl : l≤DrawWork.sampleLimit n) (hN : N≤DrawWork.sampleLimit n) :
    (ScreenedPairMachine.trace false a A ha hd hp k l N t th K cap i h tape).cap ≤ cap+(3*n^2+2)*DrawWork.sampleLimit n :=
  count_upper n a.edges.length k l N cap _ _ hm hk hl hN (draw_cap a A ha hd hp k l N cap i tape)

theorem ordinary_cap (j : Fin 3) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots)
    (hd : 0<a.width) (hp : (padding n a.width).Nonempty) (cap i : ℕ) (h : Hidden G) (tape : ℕ → Fin 2)
    (hm : a.edges.length≤n^2) (hD : a.width≤n) :
    (result false j a A ha hd hp 0 0 cap i h tape).cap ≤ cap+(3*n^2+2)*DrawWork.sampleLimit n := by
  simp only [result,maskThreshold,rowThreshold,screenDraws,witnessDraws,Bool.false_eq_true,if_false]
  let t := a.width/ordinaryDivisor
  let k := maskDraws n a.width t
  let N := trials n (denominator a.width (exponent j))
  have hh := DrawWork.input_limits hD t (denominator a.width (exponent j))
  exact ordinary_trace_cap a A ha hd hp k flagDraws N t t _ cap i h tape hm hh.2.2.1 hh.2.2.2.2.2 hh.2.2.2.1

end OptimalSorting.StageCallMachine
