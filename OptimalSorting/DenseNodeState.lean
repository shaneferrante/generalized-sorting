import OptimalSorting.DenseNodeRAM

namespace OptimalSorting.DenseNodeMachine
open Model Incidences Finset SampleCount PairParameters CallTrace GeneralizedSorting.Machine
open PairDrawMachine StageParametersMachine
variable {n : ℕ} {G : Graph n}

def growth (n : ℕ) := (3*n^2+2)*(DrawWork.sampleLimit n+1)

private theorem draws_cap (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N cap i : ℕ) (tape : ℕ → Fin 2) :
    ((SeedDraw.seeded a A hd hp k l N).path tape cap i).cap≤
      cap+(a.edges.length*(l+1)+(a.edges.length*k+N+(a.edges.length*k+N))) := by
  let args : Store 49 := fun j => match j.val with
    | 38 => SplitMachine.table a true | 39 => SplitMachine.table a false | 40 => PhysicalCellMachine.liveMask a A
    | 41 => Data.unary a.width | 42 => Data.unary k | 43 => Data.unary (l+1) | 44 => Data.unary N
    | 45 => Data.unary n | _ => .nil
  have hin : Args a A k (l+1) N args := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact (SeedDraw.seeded_checked a A ha hd hp k l N args hin).cap tape cap i

theorem cap_bound (F : Finset (Edge G)) (pred : Edge G → Bool) (cut q M cap i : ℕ) (hM : M≤(2*(n+1))^7)
    (h : Hidden G) (bits : ℕ → Bool) : (result F pred cut q M cap i h bits).cap≤cap+growth n := by
  simp only [result]
  split
  next ok =>
    let D := F.card ⌈/⌉ n
    let a := predictArray F pred D
    let k := maskDraws n D (maskThreshold true D M)
    let l := screenDraws true n M
    let N := witnessDraws true n D (StageCallMachine.exponent 0)
    have dims := StageCallMachine.dimensions true n D q M (StageCallMachine.exponent 0) (Partial.density_bounds F ok.2.2).2.1 hM
    have h := draws_cap a a.allSlots (Subset.refl _) ok.2.1 (padding_pos n D ok.2.2 ok.2.1) k l N cap i (SamplerWork.coinTape bits)
    have len : a.edges.length≤n^2 := (edgeList_length F).le.trans (Partial.edge_count F)
    exact StageCallMachine.count_upper n a.edges.length k (l+1) N cap _ _ len
      (dims.2.2.1.trans (Nat.le_succ _)) (Nat.succ_le_succ dims.2.2.2.1) (dims.2.2.2.2.trans (Nat.le_succ _)) h
  next => exact Nat.le_add_right .. 

theorem result_subset (F : Finset (Edge G)) (pred : Edge G → Bool) (cut q M cap i : ℕ) (h : Hidden G) (bits : ℕ → Bool)
    (Y : Finset (Edge G)) (hy : (result F pred cut q M cap i h bits).value=some Y) : Y⊆F := by
  simp only [result] at hy
  split at hy
  · obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp hy
    exact Partial.finish_subset F _ _ _
  · obtain rfl : F=Y := Option.some.inj hy
    exact Subset.refl _

end OptimalSorting.DenseNodeMachine
