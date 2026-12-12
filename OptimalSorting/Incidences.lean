import OptimalSorting.DegreeSplit
import OptimalSorting.SampledSearch

/-! One physical edge per incidence. A transpose changes the side and reverses the
rank convention, leaving the legal comparison and its predicted answer unchanged. -/
namespace OptimalSorting.Incidences
open Finset Model DegreeSplit SearchProgram

variable {n : ℕ} {G : Graph n}

structure Array (G : Graph n) where
  edges : List (Edge G)
  nodup : edges.Nodup
  predict : Edge G → Bool
  width : ℕ

namespace Array
variable (a : Array G)

def allSlots := range a.edges.length

def arc (e : Edge G) := oriented e.val (a.predict e)

def vertex (head : Bool) (j : ℕ) := ((a.edges[j]?).map fun e =>
  if head then ((a.arc e).2 : ℕ) else ((a.arc e).1 : ℕ)).getD 0

def code (head : Bool) := copy a.allSlots (a.vertex head) a.width

theorem vertex_at {j : ℕ} (hj : j < a.edges.length) (head : Bool) :
    a.vertex head j = if head then ((a.arc a.edges[j]).2 : ℕ) else ((a.arc a.edges[j]).1 : ℕ) := by
  simp [vertex,List.getElem?_eq_getElem hj]

theorem code_vertex {i j : ℕ} {head : Bool} (he : a.code head i = a.code head j) :
    a.vertex head i = a.vertex head j := (Nat.pair_eq_pair.mp he).1

theorem arc_inj {e f : Edge G} (he : a.arc e = a.arc f) : e = f := by
  have he₁ := G.canonical e.val e.property
  have hf₁ := G.canonical f.val f.property
  obtain ⟨⟨u,v⟩,hu⟩ := e
  obtain ⟨⟨x,y⟩,hx⟩ := f
  change u < v at he₁
  change x < y at hf₁
  unfold arc oriented at he
  split at he <;> split at he <;> simp only [Prod.mk.injEq] at he <;> obtain ⟨rfl,rfl⟩ := he <;>
    first | rfl | exact (lt_asymm he₁ hf₁).elim

theorem cell_inj {i j : ℕ} (hi : i ∈ a.allSlots) (hj : j ∈ a.allSlots) (reverse : Bool)
    (hr : a.code reverse i = a.code reverse j) (hc : a.code (!reverse) i = a.code (!reverse) j) : i = j := by
  have hri := a.code_vertex hr
  have hci := a.code_vertex hc
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  rw [a.vertex_at hi',a.vertex_at hj'] at hri hci
  have he : a.arc a.edges[i] = a.arc a.edges[j] := by
    cases reverse <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte] at hri hci <;> apply Prod.ext <;> apply Fin.ext <;> assumption
  exact List.Nodup.getElem_inj_iff a.nodup |>.mp (a.arc_inj he)

def cells (R : Finset ℕ) (reverse : Bool) (u y : ℕ) :=
  R.filter fun j => a.code reverse j = u ∧ a.code (!reverse) j = y

def neighbors (R : Finset ℕ) (reverse : Bool) (y : ℕ) :=
  (R.filter fun j => a.code (!reverse) j = y).image (a.code reverse)

theorem cells_nonempty (R : Finset ℕ) (reverse : Bool) (u y : ℕ) :
    (a.cells R reverse u y).Nonempty ↔ u ∈ a.neighbors R reverse y := by
  simp [cells,neighbors,Finset.Nonempty,and_left_comm,and_comm]

def physical (R : Finset ℕ) (hr : R ⊆ a.allSlots) (reverse : Bool) (u y : ℕ) : Option (Edge G × Bool) :=
  if hc : (a.cells R reverse u y).Nonempty then
    let j := (a.cells R reverse u y).min' hc
    have hj : j ∈ R := (mem_filter.mp (min'_mem _ hc)).1
    let e := a.edges[j]'(mem_range.mp (hr hj))
    some (e,a.predict e)
  else none

def layout (R : Finset ℕ) (hr : R ⊆ a.allSlots) (reverse : Bool) (quota : ℕ) : Layout G where
  neighbors := a.neighbors R reverse
  row := a.code reverse
  col := a.code (!reverse)
  quotaSize := quota
  lookup := a.physical R hr reverse
  present := by
    intro u y
    unfold physical
    split <;> simp_all [← a.cells_nonempty]

theorem physical_at (R : Finset ℕ) (hr : R ⊆ a.allSlots) (reverse : Bool) {j : ℕ} (hj : j ∈ R) :
    a.physical R hr reverse (a.code reverse j) (a.code (!reverse) j) =
      some (a.edges[j]'(mem_range.mp (hr hj)),a.predict (a.edges[j]'(mem_range.mp (hr hj)))) := by
  let C := a.cells R reverse (a.code reverse j) (a.code (!reverse) j)
  have hjC : j ∈ C := by simp [C,cells,hj]
  have hc : C.Nonempty := ⟨j,hjC⟩
  have hz := mem_filter.mp (min'_mem C hc)
  have he := a.cell_inj (hr hz.1) (hr hj) reverse hz.2.1 hz.2.2
  dsimp only [C] at hc he
  simp only [physical,dif_pos hc,he]

theorem degree (R : Finset ℕ) (hr : R ⊆ a.allSlots) (reverse : Bool) (y : ℕ) (hw : 0 < a.width) :
    (a.neighbors R reverse y).card ≤ a.width :=
  card_image_le.trans (degree_le a.allSlots R hr (a.vertex (!reverse)) hw y)

theorem copies (R : Finset ℕ) (hr : R ⊆ a.allSlots) (head : Bool)
    (hw : 0 < a.width) (hsize : a.edges.length ≤ n*a.width) :
    (R.image (a.code head)).card ≤ 2*n := by
  apply copies_le_two_n a.allSlots R hr (a.vertex head) _ _ _ hw
  · simpa [allSlots] using hsize
  · intro j hj
    rw [a.vertex_at (mem_range.mp hj)]
    split <;> exact Fin.isLt _

theorem eligible_at (h : Hidden G) (R P : Finset ℕ) (hr : R ⊆ a.allSlots)
    (reverse : Bool) (q : ℕ) (negative : ℕ → Bool) {j : ℕ} :
    j ∈ (a.layout R hr reverse q).eligible h R P negative ↔
      j ∈ P ∧ ∃ hj : j ∈ R, h.answer (a.edges[j]'(mem_range.mp (hr hj))) ≠ a.predict (a.edges[j]'(mem_range.mp (hr hj))) ∧
        negative (a.code (!reverse) j) = true := by
  by_cases hj : j ∈ R
  · simp [Layout.eligible,Layout.slot,layout,hj,a.physical_at R hr reverse hj]
  · simp [Layout.eligible,Layout.slot,layout,hj]


def maxRank (h : Hidden G) := univ.sup h.rank

def rank (h : Hidden G) (reverse : Bool) (c : ℕ) : ℕ :=
  let v := (Nat.unpair c).1
  if hv : v < n then
    let r := h.rank ⟨v,hv⟩
    if reverse then maxRank h - r else r
  else 0

theorem rank_at (h : Hidden G) (reverse side : Bool) {j : ℕ} (hj : j ∈ a.allSlots) :
    let e := a.edges[j]'(mem_range.mp hj)
    let v := if side then (a.arc e).2 else (a.arc e).1
    rank h reverse (a.code side j) = if reverse then maxRank h - h.rank v else h.rank v := by
  have hh := mem_range.mp hj
  cases side <;> simp [rank,code,copy,Nat.unpair_pair,a.vertex_at hh]

theorem arc_order (h : Hidden G) (e : Edge G) :
    (h.answer e = a.predict e → h.rank (a.arc e).1 < h.rank (a.arc e).2) ∧
    (h.answer e ≠ a.predict e → h.rank (a.arc e).2 < h.rank (a.arc e).1) := by
  have ht := oriented_rank_lt h e
  cases hb : h.answer e <;> cases hp : a.predict e <;> simp_all [arc,oriented]

theorem cell_order (h : Hidden G) (reverse : Bool) {j : ℕ} (hj : j ∈ a.allSlots) :
    let e := a.edges[j]'(mem_range.mp hj)
    let r := rank h reverse
    (h.answer e = a.predict e → r (a.code reverse j) < r (a.code (!reverse) j)) ∧
    (h.answer e ≠ a.predict e → r (a.code (!reverse) j) < r (a.code reverse j)) := by
  let e := a.edges[j]'(mem_range.mp hj)
  have ho := a.arc_order h e
  have h₁ : h.rank (a.arc e).1 ≤ maxRank h := le_sup (s := univ) (f := h.rank) (mem_univ _)
  have h₂ : h.rank (a.arc e).2 ≤ maxRank h := le_sup (s := univ) (f := h.rank) (mem_univ _)
  cases reverse <;> simp only [a.rank_at _ _ _ hj,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  · exact ho
  · constructor
    · intro hc; have := ho.1 hc; change maxRank h - h.rank (a.arc e).2 < maxRank h - h.rank (a.arc e).1; omega
    · intro hc; have := ho.2 hc; change maxRank h - h.rank (a.arc e).1 < maxRank h - h.rank (a.arc e).2; omega

theorem good_rank (h : Hidden G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (reverse : Bool) (q : ℕ)
    (u y : ℕ) (hh : u ∈ ((a.layout R hr reverse q).truth h).good y) :
    rank h reverse u < rank h reverse y := by
  obtain ⟨hu,hg⟩ := mem_filter.mp hh
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  have hR : j ∈ R := (mem_filter.mp hj).1
  have hy : a.code (!reverse) j = y := (mem_filter.mp hj).2
  subst y
  apply (a.cell_order h reverse (hr hR)).1
  simpa [layout,a.physical_at R hr reverse hR] using hg

/-- Both directions of the search now use physical graph answers and satisfy the
order hypotheses of Equation (1), even on a restriction of the initial split. -/
theorem physical_sampled_loss (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (hP : P.Nonempty) (reverse : Bool) (q : ℕ) (negative : ℕ → Bool)
    (K N : ℕ) (hK : 0 < K) (hN : 0 < N) :
    let p := a.layout R hr reverse q
    let E := p.eligible h R P negative
    let μ := (N:ℝ)*(E.card/(P.card:ℝ))
    SampleCount.average (fun w : SampleCount.Tape N P =>
      (p.reportLoss E (run h tape (p.sampled R P negative K w) i).value : ℝ)) ≤
      28*(P.card/(N:ℝ))*K*(1+Real.log (4+μ/K)) := by
  apply Layout.sampled_loss_bound _ _ _ _ _ _ hP _ (rank h reverse) (rank h reverse)
    _ (a.good_rank h R hr reverse q) K N hK hN
  intro j hj
  obtain ⟨_,hj,hm,_⟩ := (a.eligible_at h R P hr reverse q negative).mp hj
  exact (a.cell_order h reverse (hr hj)).2 hm

end Array
end OptimalSorting.Incidences
